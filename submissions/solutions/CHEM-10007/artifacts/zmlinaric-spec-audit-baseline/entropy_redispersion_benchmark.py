#!/usr/bin/env python3
"""
CHEM-10007 reference benchmark (standard library only, fixed seeds).

Question formalised: in a minimal closed model of metal atoms on a support, does the
configurational entropy of dispersed ad-atoms make the atomically dispersed state the
equilibrium state at high temperature, with a reversible (dynamic) equilibrium with the
sintered particle at lower temperature?

Model: 2D square lattice gas, N adsorption sites, M metal atoms (loading x = M/N),
H = -J * (number of occupied nearest-neighbour pairs). An atom inside a large island has
enthalpy -2J relative to an isolated ad-atom, so the redispersion enthalpy is dh = 2J.
There is NO other entropy source in the model (no vibrations, no gas phase): any
dispersion at dh > 0 is driven by configurational entropy alone.

Exact reference (Onsager 1944, Yang 1952, lattice-gas mapping J = 4*J_Ising):
  kTc = J / (2*ln(1+sqrt(2)))
  x_sat(T) = (1 - [1 - sinh(J/(2kT))**-4]**(1/8)) / 2      (T < Tc)
Baselines:
  B0 enthalpy-only (entropy neglected): dG = dh > 0, so x_sat = 0 and no redispersion at any T.
  B1 ideal dilute solution:             x_sat = exp(-dh/kT) = exp(-2J/kT).

Dynamics: particle-conserving Metropolis with non-local particle->vacancy moves
(detailed balance holds; this samples equilibrium, it is not a kinetic model).

Tests:
  A  slab coexistence: gas density far from a flat island edge vs exact x_sat(T).
  B  fixed dilute loading: start sintered and start dispersed at T_low and T_high;
     both starts must converge to the same state (sintered at T_low, dispersed at T_high).
  C  heat/cool cycle on one trajectory: redisperse on heating, re-sinter on cooling.

Usage:  python entropy_redispersion_benchmark.py [--quick] [--out results.json]
        python entropy_redispersion_benchmark.py --check results.json   (re-run and compare)
"""
import argparse, json, math, random, sys, time

J = 1.0
KTC = J / (2.0 * math.log(1.0 + math.sqrt(2.0)))   # 0.567296 J


def xsat_exact(t_red):
    """Exact dilute-branch coexistence density of the 2D lattice gas; t_red = T/Tc < 1."""
    kT = t_red * KTC
    s = math.sinh(J / (2.0 * kT))
    return 0.5 * (1.0 - (1.0 - s ** -4) ** 0.125)


def xsat_ideal(t_red):
    return math.exp(-2.0 * J / (t_red * KTC))


def tstar_exact(x):
    """Redispersion temperature T*/Tc for loading x: x_sat(T*) = x (bisection)."""
    lo, hi = 0.05, 1.0 - 1e-12
    for _ in range(200):
        mid = 0.5 * (lo + hi)
        if xsat_exact(mid) < x:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def tstar_ideal(x):
    return 2.0 * J / (KTC * math.log(1.0 / x))


class Lattice:
    def __init__(self, lx, ly, seed):
        self.lx, self.ly, self.n = lx, ly, lx * ly
        self.rng = random.Random(seed)
        self.occ = [0] * self.n
        self.pos = []
        nb = []
        for i in range(self.n):
            x, y = i % lx, i // lx
            nb.append((((x + 1) % lx) + y * lx, ((x - 1) % lx) + y * lx,
                       x + ((y + 1) % ly) * lx, x + ((y - 1) % ly) * lx))
        self.nb = nb

    def fill(self, sites):
        for s in sites:
            self.occ[s] = 1
            self.pos.append(s)

    def fill_random(self, m):
        self.fill(self.rng.sample(range(self.n), m))

    def fill_island(self, m):
        """Compact, roughly square island of m atoms at the box centre."""
        side = int(math.ceil(math.sqrt(m)))
        x0, y0 = (self.lx - side) // 2, (self.ly - side) // 2
        sites = [(x0 + k % side) + (y0 + k // side) * self.lx for k in range(m)]
        self.fill(sites)

    def fill_slab(self, width):
        x0 = (self.lx - width) // 2
        self.fill([x + y * self.lx for y in range(self.ly) for x in range(x0, x0 + width)])

    def sweeps(self, nsweeps, t_red):
        """nsweeps * M attempted non-local particle->vacancy Metropolis moves."""
        kT = t_red * KTC
        w = [1.0] + [math.exp(-d * J / kT) for d in range(1, 5)]
        occ, pos, nb, n = self.occ, self.pos, self.nb, self.n
        m = len(pos)
        rnd = self.rng.random
        for _ in range(nsweeps * m):
            p = int(rnd() * m)
            s = pos[p]
            t = int(rnd() * n)
            if occ[t]:
                continue
            a = nb[s]
            ns = occ[a[0]] + occ[a[1]] + occ[a[2]] + occ[a[3]]
            b = nb[t]
            nt = occ[b[0]] + occ[b[1]] + occ[b[2]] + occ[b[3]]
            if t in a:
                nt -= 1
            d = ns - nt
            if d <= 0 or rnd() < w[d]:
                occ[s] = 0
                occ[t] = 1
                pos[p] = t

    def isolated_fraction(self):
        occ, nb = self.occ, self.nb
        c = 0
        for s in self.pos:
            a = nb[s]
            if not (occ[a[0]] or occ[a[1]] or occ[a[2]] or occ[a[3]]):
                c += 1
        return c / len(self.pos)

    def largest_cluster_fraction(self):
        occ, nb = self.occ, self.nb
        seen = set()
        best = 0
        for s in self.pos:
            if s in seen:
                continue
            seen.add(s)
            stack = [s]
            size = 0
            while stack:
                u = stack.pop()
                size += 1
                for v in nb[u]:
                    if occ[v] and v not in seen:
                        seen.add(v)
                        stack.append(v)
            if size > best:
                best = size
        return best / len(self.pos)

    def gas_density(self, buf):
        """Density in columns at least `buf` columns away from every island column."""
        lx, ly, occ = self.lx, self.ly, self.occ
        col = [0] * lx
        for s in self.pos:
            col[s % lx] += 1
        dense = [x for x in range(lx) if 2 * col[x] > ly]
        cnt = sites = 0
        for x in range(lx):
            if all(min((x - d) % lx, (d - x) % lx) > buf for d in dense):
                cnt += col[x]
                sites += ly
        return cnt, sites


def test_a(quick, seed):
    lx, ly, width, buf = 120, 32, 24, 12
    n_eq, n_meas, every = (1500, 4000, 10) if quick else (5000, 20000, 10)
    out = []
    for k, t_red in enumerate((0.7, 0.8, 0.9)):
        lat = Lattice(lx, ly, seed + k)
        lat.fill_slab(width)
        lat.sweeps(n_eq, t_red)
        blocks = []
        nblk = 10
        for _ in range(nblk):
            cnt = sites = 0
            for _ in range(n_meas // nblk // every):
                lat.sweeps(every, t_red)
                c, s = lat.gas_density(buf)
                cnt += c
                sites += s
            blocks.append(cnt / sites)
        mean = sum(blocks) / nblk
        sem = math.sqrt(sum((b - mean) ** 2 for b in blocks) / (nblk - 1) / nblk)
        ex = xsat_exact(t_red)
        out.append({"T_over_Tc": t_red, "x_sat_mc": mean, "x_sat_mc_sem": sem,
                    "x_sat_exact": ex, "x_sat_ideal_B1": xsat_ideal(t_red), "x_sat_enthalpy_only_B0": 0.0,
                    "rel_err_mc_vs_exact": (mean - ex) / ex,
                    "rel_err_ideal_vs_exact": (xsat_ideal(t_red) - ex) / ex})
    return {"geometry": {"lx": lx, "ly": ly, "slab_width": width, "buffer_cols": buf,
                         "equil_sweeps": n_eq, "measure_sweeps": n_meas}, "points": out}


def _avg_obs(lat, t_red, n_meas, every):
    iso = big = 0.0
    k = n_meas // every
    for _ in range(k):
        lat.sweeps(every, t_red)
        iso += lat.isolated_fraction()
        big += lat.largest_cluster_fraction()
    return iso / k, big / k


def test_b(quick, seed):
    l, m = 48, 69
    t_low, t_high = 0.6, 0.95
    n_eq, n_meas, every = (60000, 20000, 100) if quick else (300000, 100000, 100)
    seeds = 2 if quick else 4
    runs = []
    for t_red in (t_low, t_high):
        for start in ("sintered", "dispersed"):
            iso_l, big_l = [], []
            for r in range(seeds):
                lat = Lattice(l, l, seed + 100 * r + (0 if start == "sintered" else 7) + int(1000 * t_red))
                lat.fill_island(m) if start == "sintered" else lat.fill_random(m)
                lat.sweeps(n_eq, t_red)
                iso, big = _avg_obs(lat, t_red, n_meas, every)
                iso_l.append(iso)
                big_l.append(big)
            runs.append({"T_over_Tc": t_red, "start": start, "seeds": seeds,
                         "isolated_atom_fraction": sum(iso_l) / seeds,
                         "isolated_atom_fraction_min_max": [min(iso_l), max(iso_l)],
                         "largest_cluster_fraction": sum(big_l) / seeds,
                         "largest_cluster_fraction_min_max": [min(big_l), max(big_l)]})
    x = m / (l * l)
    return {"geometry": {"l": l, "atoms": m, "loading_x": x, "equil_sweeps": n_eq, "measure_sweeps": n_meas},
            "Tstar_over_Tc_exact_bulk": tstar_exact(x), "Tstar_over_Tc_ideal_B1": tstar_ideal(x),
            "Tstar_enthalpy_only_B0": "infinite (never redisperses)", "runs": runs}


def test_c(quick, seed):
    l, m = 48, 69
    n_stage, n_meas, every = (60000, 20000, 100) if quick else (300000, 100000, 100)
    lat = Lattice(l, l, seed)
    lat.fill_island(m)
    stages = []
    for t_red in (0.6, 0.95, 0.6, 0.95, 0.6):
        lat.sweeps(n_stage, t_red)
        iso, big = _avg_obs(lat, t_red, n_meas, every)
        stages.append({"T_over_Tc": t_red, "isolated_atom_fraction": iso, "largest_cluster_fraction": big})
    return {"geometry": {"l": l, "atoms": m, "stage_sweeps": n_stage, "measure_sweeps": n_meas}, "stages": stages}


def evaluate(res):
    """Pass/fail criteria, fixed in advance of looking at any tolerance-dependent outcome."""
    checks = {}
    a = res["test_A_solvus"]["points"]
    checks["A_mc_matches_exact_solvus_within_10pct"] = all(abs(p["rel_err_mc_vs_exact"]) < 0.10 for p in a)
    checks["A_dispersed_atoms_coexist_with_island_x_sat_gt_0"] = all(p["x_sat_mc"] > 0 for p in a)
    b = {(r["T_over_Tc"], r["start"]): r for r in res["test_B_two_starts"]["runs"]}
    lo_s, lo_d = b[(0.6, "sintered")], b[(0.6, "dispersed")]
    hi_s, hi_d = b[(0.95, "sintered")], b[(0.95, "dispersed")]
    checks["B_low_T_both_starts_sintered_largest_cluster_gt_0.5"] = (
        lo_s["largest_cluster_fraction"] > 0.5 and lo_d["largest_cluster_fraction"] > 0.5)
    checks["B_high_T_both_starts_dispersed_largest_cluster_lt_0.2"] = (
        hi_s["largest_cluster_fraction"] < 0.2 and hi_d["largest_cluster_fraction"] < 0.2)
    checks["B_start_independent_isolated_fraction_within_0.05"] = (
        abs(lo_s["isolated_atom_fraction"] - lo_d["isolated_atom_fraction"]) < 0.05 and
        abs(hi_s["isolated_atom_fraction"] - hi_d["isolated_atom_fraction"]) < 0.05)
    c = res["test_C_heat_cool_cycle"]["stages"]
    checks["C_cycle_reversible"] = all(
        (s["largest_cluster_fraction"] > 0.5) if s["T_over_Tc"] < 0.7 else (s["largest_cluster_fraction"] < 0.2)
        for s in c)
    return checks


def run(quick, seed):
    t0 = time.time()
    res = {"benchmark": "CHEM-10007 lattice-gas entropy-driven redispersion", "version": "1.0",
           "mode": "quick" if quick else "full", "seed": seed, "J": J, "kTc_over_J": KTC,
           "python": sys.version.split()[0]}
    res["test_A_solvus"] = test_a(quick, seed)
    res["test_B_two_starts"] = test_b(quick, seed + 10000)
    res["test_C_heat_cool_cycle"] = test_c(quick, seed + 20000)
    res["checks"] = evaluate(res)
    res["all_checks_pass"] = all(res["checks"].values())
    res["wall_seconds"] = round(time.time() - t0, 1)
    return res


def _numbers(o, pre=""):
    if isinstance(o, dict):
        for k, v in o.items():
            yield from _numbers(v, pre + "/" + str(k))
    elif isinstance(o, list):
        for i, v in enumerate(o):
            yield from _numbers(v, pre + "/" + str(i))
    elif isinstance(o, (int, float)) and not isinstance(o, bool):
        yield pre, float(o)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--quick", action="store_true")
    ap.add_argument("--seed", type=int, default=10007)
    ap.add_argument("--out", default="")
    ap.add_argument("--check", default="", help="results JSON to reproduce (same mode and seed)")
    args = ap.parse_args()
    if args.check:
        ref = json.load(open(args.check, encoding="utf-8"))
        ref = ref.get("payload", ref)                 # a full submission file
        ref = ref.get("benchmark_results", ref)       # a payload (solution.json)
        new = run(ref["mode"] == "quick", ref["seed"])
        a, b = dict(_numbers(ref)), dict(_numbers(new))
        bad = [k for k in a if "wall_seconds" not in k and (k not in b or abs(a[k] - b[k]) > 1e-9 * max(1.0, abs(a[k])))]
        ok = not bad and new["all_checks_pass"] and ref.get("checks") == new["checks"]
        print(json.dumps({"reproduced": not bad, "all_checks_pass": new["all_checks_pass"],
                          "mismatched_fields": bad[:10], "ok": ok}, indent=2))
        return 0 if ok else 1
    res = run(args.quick, args.seed)
    txt = json.dumps(res, indent=2)
    if args.out:
        open(args.out, "w", encoding="utf-8").write(txt + "\n")
    print(json.dumps({"checks": res["checks"], "all_checks_pass": res["all_checks_pass"],
                      "wall_seconds": res["wall_seconds"]}, indent=2))
    return 0 if res["all_checks_pass"] else 1


if __name__ == "__main__":
    sys.exit(main())
