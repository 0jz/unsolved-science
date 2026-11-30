"""CHEM-10006-B2 offline radiative and accounting witness (Python 3.12)."""
import argparse
from bisect import bisect_right
import csv
from functools import cache
from hashlib import sha256
import json
from math import asinh, ceil, exp, expm1, fsum, inf, isclose, isfinite, log, log1p, pi, sqrt
from pathlib import Path

Q, H, C = 1.602176634e-19, 6.62607015e-34, 299792458
KB, NA = 1.380649e-23, 6.02214076e23
F, R = Q * NA, KB * NA
T_REF, T_CELL, T_SUN = 298.15, 300.0, 5778.0
KT, KS = KB * T_CELL / Q, KB * T_SUN / Q
GIBBS, HHV, LHV, MOLAR_MASS = 237141, 285830, 241826, 0.00201588
REV = GIBBS / (2 * F)
HC_NM_EV = H * C * 1e9 / Q
PREF = 2 * pi * Q**4 / (H**3 * C**2)
CSV_SHA = "8db5699bad428cf5e4e6a76fdb989a5a9269caf3279b06224d6639f2ae3c49fd"
LOSSES = (0.0, 0.37, 0.40, 0.60, 0.80, 1.00)
GAP_CAP, BOTTOM_MIN = 4.0, 0.08
TOL = 0.025  # A/m²; numerical enclosure, without directed floating-point rounding.
# Starting points accelerate the search; the gap-box bounds independently check the result.
AM_SEEDS = ((1.3953, 0.5098), (1.5240, 0.7513), (1.5378, 0.7673), (1.5984, 0.9349),
            (1.6969, 1.0444), (1.7767, 1.1715), (1.7191, 1.1112))
BB_SEEDS = ((1.3638, 0.5384), (1.5186, 0.7772), (1.5318, 0.7959), (1.6213, 0.9185),
            (1.7133, 1.0383), (1.8071, 1.1560), (1.7313, 1.0612))


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def spectrum():
    """Read the pinned wavelength and global-tilt columns beside this script."""
    path = Path(__file__).resolve().with_name("astmg173_am15g.csv")
    require(sha256(path.read_bytes()).hexdigest() == CSV_SHA, "Unexpected G173 CSV digest")
    with path.open(encoding="ascii", newline="") as handle:
        reader = csv.reader(handle)
        require(next(reader) == ["wavelength_nm", "global_tilt_W_m2_nm"], "Unexpected G173 header")
        points = [(float(w), float(i)) for w, i in reader]
    wavelengths, irradiances = zip(*points)
    require(len(points) == 2002 and wavelengths[0] == 280 and wavelengths[-1] == 4000,
            "Unexpected G173 grid")
    require(all(a < b for a, b in zip(wavelengths, wavelengths[1:]))
            and all(isfinite(i) and i >= 0 for i in irradiances), "Invalid G173 values")
    power = fsum((b - a) * (i + j) / 2 for (a, i), (b, j) in zip(points, points[1:]))

    def exact_segment(a, b, i, j):
        # Exact current integral for linearly interpolated irradiance times wavelength.
        return (b - a) * (i * (2 * a + b) + j * (a + 2 * b)) / (6 * HC_NM_EV)

    cumulative = [0.0]
    for (a, i), (b, j) in zip(points, points[1:]):
        cumulative.append(cumulative[-1] + exact_segment(a, b, i, j))

    def generation(gap):
        cutoff = HC_NM_EV / gap
        if cutoff <= wavelengths[0]:
            return 0.0
        if cutoff >= wavelengths[-1]:
            return cumulative[-1]
        left = bisect_right(wavelengths, cutoff) - 1
        a, b = wavelengths[left:left + 2]
        i, j = irradiances[left:left + 2]
        return cumulative[left] + exact_segment(a, cutoff, i, i + (j - i) * (cutoff - a) / (b - a))

    return power, generation, cumulative[-1] / Q


def tail(gap, kt, voltage=0.0, stop=inf):
    """Full hemispherical current-equivalent Planck integral above the gap."""
    x = (gap - voltage) / kt
    if x <= 0:
        return inf
    ratio = exp(-x)
    if not ratio:
        return 0.0
    scale, tail_factor = PREF * kt, ratio / (-expm1(-x))
    total, weight, n = 0.0, ratio, 1
    while True:
        k_n = kt / n
        term = weight * (gap**2 + 2 * gap * k_n + 2 * k_n**2) / n
        total += term
        if scale * total > stop or term * tail_factor <= 2e-14 * total:
            return scale * total
        weight *= ratio
        n += 1


@cache
def ambient(gap):
    return tail(gap, KT)


def loss(gap, voltage, faces=1, budget=inf):
    dark = ambient(gap)
    return faces * (tail(gap, KT, voltage, dark + budget / faces) - dark)


@cache
def first_terms(gap):
    return (exp(-gap / KT),
            PREF * KT * (gap**2 + 2 * gap * KT + 2 * KT**2),
            PREF * KT * (gap**2 + gap * KT + KT**2 / 2) / 2)


def voltage_upper(gap, budget, faces=1):
    """Invert two positive terms of radiative loss to bound voltage from above."""
    s0, a1, a2 = first_terms(gap)
    budget /= faces
    b = a1 + 2 * a2 * s0
    increase = 2 * budget / (b + sqrt(b**2 + 4 * a2 * budget))
    return min(gap, max(0.0, gap + KT * log(s0 + increase)))


def can_supply(cells, load, current, faces=1, *, upper_bound=False):
    budgets = [generation - current for gap, generation in cells]
    if min(budgets) < 0:
        return False
    if len(cells) == 1:
        return loss(cells[0][0], load, faces, budgets[0]) <= budgets[0]
    (top, _), (bottom, _) = cells
    bt, bb = budgets
    lo = max(0.0, load - voltage_upper(bottom, bb, faces))
    hi = min(load, voltage_upper(top, bt, faces))
    if lo > hi:
        return False
    if loss(top, lo, faces, bt) > bt or loss(bottom, load - hi, faces, bb) > bb:
        return False
    if loss(top, hi, faces, bt) > bt:
        # Monotone radiative loss brackets the maximum top-cell voltage.
        # A local derivative jump is checked before it updates either endpoint.
        for _ in range(4):
            value = loss(top, hi, faces)
            probe = max(lo, hi - 1e-7)
            if probe == hi or not isfinite(value):
                break
            slope = (value - loss(top, probe, faces)) / (hi - probe)
            if slope <= 0:
                break
            trial = max(lo, hi - (value - bt) / slope - 1e-11)
            if loss(top, trial, faces, bt) <= bt:
                lo = trial
                if loss(top, min(hi, lo + 4e-11), faces, bt) > bt:
                    hi = min(hi, lo + 4e-11)
                    break
            else:
                hi = trial
        for _ in range(38):
            if hi - lo <= 4e-11:
                break
            mid = (lo + hi) / 2
            if loss(top, mid, faces, bt) <= bt:
                lo = mid
            else:
                hi = mid
        if not upper_bound:
            hi = lo
    return loss(bottom, load - hi, faces, bb) <= bb


def operating(cells, load_curve, faces=1):
    low, high = 0.0, min(generation for gap, generation in cells)
    if not can_supply(cells, load_curve(0.0), 0.0, faces):
        return 0.0
    for _ in range(36):
        mid = (low + high) / 2
        if can_supply(cells, load_curve(mid), mid, faces):
            low = mid
        else:
            high = mid
    return low


def make_cells(gaps, sun):
    if len(gaps) == 1:
        return ((gaps[0], sun(gaps[0])),)
    top, bottom = gaps
    return ((top, sun(top)), (bottom, sun(bottom) - sun(top)))


def maximize(sun, load_curve, tandem, seeds):
    """Enclose the maximum using favorable generation and emission per gap box."""
    start = load_curve(0.0)
    best, gaps = 0.0, ()
    for seed in seeds:
        value = operating(make_cells(seed, sun), load_curve)
        if value > best:
            best, gaps = value, seed

    boxes = [(start / 2, GAP_CAP, BOTTOM_MIN, GAP_CAP) if tandem else (start, GAP_CAP)]
    best_floor = max(0.0, sun(GAP_CAP))
    if tandem:
        single = maximize(sun, lambda j: load_curve(j) - BOTTOM_MIN, False,
                          ((start + 0.15,), (start + 0.23,), (2.05,)))
        best_floor = max(best_floor, single[2])
    while boxes:
        box = boxes.pop()
        a, b = box[:2]
        if tandem:
            c, d = box[2:]
            if b <= c:
                continue
            upper = ((b, sun(a)), (d, sun(c) - sun(b)))
            middle = ((a + b) / 2, (c + d) / 2)
        else:
            upper = ((b, sun(a)),)
            middle = ((a + b) / 2,)
        threshold = best + TOL
        if not can_supply(upper, load_curve(threshold), threshold, upper_bound=True):
            continue
        if not tandem or middle[0] > middle[1]:
            cells = make_cells(middle, sun)
            if can_supply(cells, load_curve(best), best):
                value = operating(cells, load_curve)
                if value > best:
                    best, gaps = value, middle
        axis = max(range(0, len(box), 2), key=lambda i: box[i + 1] - box[i])
        a, b = box[axis:axis + 2]
        mid = (a + b) / 2
        require(mid > a and mid < b, "Gap subdivision exhausted floating-point precision")
        boxes.append(box[:axis] + (mid, b) + box[axis + 2:])
        boxes.append(box[:axis] + (a, mid) + box[axis + 2:])

    # Refine the feasible witness within the enclosure with a deterministic local search.
    offsets = (((-1,), (1,)) if not tandem else
               ((-1, 0), (1, 0), (0, -1), (0, 1), (-1, -1), (1, 1), (-1, 1), (1, -1)))
    step = 0.002
    while gaps and step > 1e-7:
        origin = gaps
        for offset in offsets:
            candidate = tuple(g + step * dx for g, dx in zip(origin, offset))
            if min(candidate) < BOTTOM_MIN or (tandem and candidate[0] <= candidate[1]):
                continue
            cells = make_cells(candidate, sun)
            if can_supply(cells, load_curve(best), best):
                value = operating(cells, load_curve)
                if value > best:
                    best, gaps = value, candidate
        step /= 2
    return best, gaps, max(best + TOL, best_floor)


def pr629_pct(gap, bottom=None, reversible=1.229):
    """Replay the finite midpoint ranges of PR #629, using its voltage by default."""
    def integral(low, high, n, exponent):
        width = (high - low) / n
        nodes = (low + (i + 0.5) * width for i in range(n))
        return width * fsum(e**exponent / expm1(e / KS) for e in nodes)

    above = integral(gap, 6, 4000, 2)
    photons = min(above, integral(bottom, 6, 4000, 2) - above) if bottom else above
    return 100 * reversible * photons / integral(0.05, 8, 8000, 3)


def operating_load(j):
    return REV + 0.37 + 2 * KT * (asinh(j / 2) + asinh(j / 20)) + 0.0002 * j


def bounds_row(sun, pin, voltage, load_curve, tandem_seed):
    onset = load_curve(0.0)
    estimates = (
        ((onset + 0.36,), (onset + 0.53,), (2.25,)),
        (tandem_seed,),
    )
    results = {}
    for label, tandem, seeds in zip(("S1", "D4"), (False, True), estimates):
        j, gaps, upper = maximize(sun, load_curve, tandem, seeds)
        results[label] = {
            "gaps_eV": gaps, "J_op_A_m2": j, "upper_J_A_m2": upper,
            "load_V": load_curve(j), "STH_pct": 100 * voltage * j / pin,
            "upper_STH_pct": 100 * voltage * upper / pin,
        }
    return results


def physics():
    pin, am, total_photons = spectrum()
    # Dilution normalizes the net hot-minus-displaced-ambient full spectrum.
    power_sun = PREF * KS**4 * pi**4 / 15
    power_ambient = PREF * KT**4 * pi**4 / 15
    dilution = pin / (power_sun - power_ambient)

    def bb(gap):
        return dilution * (tail(gap, KS) - ambient(gap))

    result = {"pin_W_m2": pin, "AM_total_photons_m2_s": total_photons, "bb_dilution": dilution,
              "rows": {}, "gaps": {}, "PR629_tandem_replay": {}, "fixed_tandem_BV": {}}
    for name, sun, seeds in (("AM1.5G", am, AM_SEEDS), ("5778K", bb, BB_SEEDS)):
        result["rows"][name] = {
            f"{eta:.2f}": bounds_row(sun, pin, REV, lambda j, eta=eta: REV + eta, seed)
            for eta, seed in zip(LOSSES, seeds)
        }
        result["rows"][name]["BV"] = bounds_row(sun, pin, REV, operating_load, seeds[-1])
        result["gaps"][name] = {}
        for gap in (1.12, 1.23, 1.60, 1.73, 1.90, 2.10, 2.40, 3.20):
            cells = make_cells((gap,), sun)
            eq_j = operating(cells, lambda j: REV)
            bv_j = operating(cells, operating_load)
            voc = [voltage_upper(gap, sun(gap), faces) for faces in (1, 2)]
            for index, faces in enumerate((1, 2)):
                lo, hi = 0.0, voc[index]
                for _ in range(42):
                    mid = (lo + hi) / 2
                    if loss(gap, mid, faces, sun(gap)) < sun(gap):
                        lo = mid
                    else:
                        hi = mid
                voc[index] = (lo + hi) / 2
            result["gaps"][name][f"{gap:.2f}"] = {
                "cutoff_nm": HC_NM_EV / gap, "Jsc_A_m2": sun(gap), "Voc_one_two_V": voc,
                "photon_pct": 100 * REV * sun(gap) / pin,
                "PR629_midpoint_Gibbs_pct": pr629_pct(gap, reversible=REV),
                "PR629_original_pct": pr629_pct(gap), "reversible_J_A_m2": eq_j,
                "reversible_pct": 100 * REV * eq_j / pin, "BV_J_A_m2": bv_j,
                "BV_load_V": operating_load(bv_j), "BV_pct": 100 * REV * bv_j / pin,
                "fixed_loss_STH_pct": {
                    f"{eta:.2f}": 100 * REV * operating(cells, lambda j: REV + eta) / pin
                    for eta in LOSSES
                },
            }
        result["fixed_tandem_BV"][name] = {}
        for top, bottom in ((1.75, 1.12), (1.60, 0.95), (1.90, 1.15)):
            cells = make_cells((top, bottom), sun)
            j = operating(cells, operating_load)
            key = f"{top:.2f}/{bottom:.2f}"
            result["fixed_tandem_BV"][name][key] = [j, operating_load(j), 100 * REV * j / pin]
    for top, bottom in ((1.75, 1.12), (1.60, 0.95)):
        key = f"{top:.2f}/{bottom:.2f}"
        j_max = min(available for gap, available in make_cells((top, bottom), am))
        result["PR629_tandem_replay"][key] = [100 * REV * j_max / pin, pr629_pct(top, bottom, REV),
                                               pr629_pct(top, bottom)]
    scale = 1000.0 / pin

    def am_normalized(gap):
        return scale * am(gap)

    result["literature_convention_replay"] = bounds_row(am_normalized, 1000.0, 1.23, lambda j: 1.23, AM_SEEDS[0])
    return result


def economics():
    gibbs, lhv, hhv = (value / (3.6e6 * MOLAR_MASS) for value in (GIBBS, LHV, HHV))
    slope = R * T_REF * log(10) / F
    ph = 14 * slope
    separation = -R * T_REF * (log(2 / 3) + log(1 / 3) / 2)
    basis = {label: {"kWh_kg": w, "kg_m2_at_1000h": [150 / w, 200 / w],
                     "max_USD_m2_for_2_per_kg": [300 / w, 400 / w]}
             for label, w in (("Gibbs", gibbs), ("LHV", lhv), ("HHV", hhv))}
    scenarios = []
    for annual in (1500, 1800, 2000):
        for eta in (0.15, 0.20):
            mass = eta * annual / lhv
            rate, capex = 0.07, 150
            floor = capex * rate / mass
            targets = {}
            for target in (2, 1):
                years = -log1p(-floor / target) / log1p(rate) if target > floor else None
                targets[str(target)] = {
                    "hours_zero_discount": capex * lhv / (eta * target), "years": years,
                    "whole_years": ceil(years) if years is not None else None,
                    "hours": years * annual if years is not None else None,
                }
            scenarios.append({"annual_kWh_m2": annual, "LHV_fraction": eta,
                              "annual_kg_m2": mass, "floor_USD_kg": floor, "targets": targets})
    return {
        "F_C_mol": F, "R_J_mol_K": R, "E_rev_V": REV, "E_tn_V": HHV / (2 * F),
        "energy_bases": basis, "HHV_over_Gibbs": HHV / GIBBS, "LHV_over_Gibbs": LHV / GIBBS,
        "pH_slope_mV": 1000 * slope, "pH14_V": ph, "pH14_pct": 100 * ph / REV,
        "pH14_residual_V": REV - ph, "pH14_kJ_mol_equivalent": ph * F / 1000,
        "pH14_kJ_mol_H2": 2 * ph * F / 1000, "assoc_scaling_exact_V": 1.60 - REV,
        "reaction_entropy_J_mol_K": (HHV - GIBBS) / T_REF,
        "dE_rev_dT_V_K": -(HHV - GIBBS) / (2 * F * T_REF),
        "separation_kJ_mol": separation / 1000, "separation_kWh_kg": separation / (3.6e6 * MOLAR_MASS),
        "capital_15_USD_m2_at_20pct_1000h_USD_kg": 15 * lhv / 200,
        "Ir_initial_t_at_1Mt_H2_year": 1e9 / (1800 * 0.15 / lhv) * 0.1 / 1e6,
        "EROI_250_to_600_kWh_primary": [150 / 600, 150 / 250],
        "EROI_100_to_250_kWh_electric": [150 / 250, 150 / 100],
        "cost_scenarios": scenarios,
    }


def check(p, e):
    require(isclose(p["pin_W_m2"], 1000.3706555734423, rel_tol=0, abs_tol=2e-8),
            "Reference irradiance regression")
    am, bb = (p["gaps"][name] for name in ("AM1.5G", "5778K"))
    for spectrum_rows in (am, bb):
        v1, v2 = spectrum_rows["1.23"]["Voc_one_two_V"]
        require(0 < v2 < v1 < REV and spectrum_rows["1.23"]["reversible_J_A_m2"] == 0,
                "The 1.23 eV no-current counterexample failed")
    require(round(am["3.20"]["photon_pct"], 2) == 1.30
            and round(bb["3.20"]["PR629_original_pct"], 2) == 3.42
            and round(bb["1.23"]["PR629_original_pct"], 2) == 43.19,
            "Photon-count replay regression")
    for spectrum_rows in p["rows"].values():
        for topology in ("S1", "D4"):
            rows = [spectrum_rows[f"{eta:.2f}"][topology] for eta in LOSSES]
            require(all(a["STH_pct"] > b["STH_pct"] for a, b in zip(rows, rows[1:])),
                    "Fixed-loss efficiency must decrease")
            for row in rows + [spectrum_rows["BV"][topology]]:
                width = row["upper_J_A_m2"] - row["J_op_A_m2"]
                require(0 <= width <= TOL + 1e-8, "The global enclosure is wider than intended")
            require(spectrum_rows["BV"][topology]["STH_pct"] < rows[1]["STH_pct"],
                    "Positive kinetic loss must reduce the 0.37 V result")
    require(abs(p["rows"]["AM1.5G"]["0.00"]["S1"]["STH_pct"] - 30.6) < 0.15
            and abs(p["rows"]["AM1.5G"]["0.00"]["D4"]["STH_pct"] - 40.0) < 0.15,
            "Published AM1.5G comparison regression")
    require(isclose(e["separation_kWh_kg"], 0.3261375, rel_tol=0, abs_tol=1e-6)
            and isclose(e["pH14_pct"], 67.396303, rel_tol=0, abs_tol=1e-6)
            and e["capital_15_USD_m2_at_20pct_1000h_USD_kg"] > 2,
            "Thermochemistry or capital-only regression")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="run numerical regression checks")
    parser.add_argument("--json", action="store_true", help="print the full machine-readable result")
    args = parser.parse_args()
    p, e = physics(), economics()
    if args.check:
        check(p, e)
    if args.json:
        print(json.dumps({"physics": p, "accounting": e, "checks_passed": args.check},
                         sort_keys=True, indent=2, allow_nan=False))
    else:
        print(f"G173 input {p['pin_W_m2']:.9f} W/m²; E_rev {e['E_rev_V']:.9f} V")
        print("Spectrum   Load        S1 STH (%)        D4 STH (%)")
        for name, rows in p["rows"].items():
            for label, values in rows.items():
                s1, d4 = (values[arch] for arch in ("S1", "D4"))
                print(f"{name:10} {label:5}  {s1['STH_pct']:.5f} to {s1['upper_STH_pct']:.5f}"
                      f"  {d4['STH_pct']:.5f} to {d4['upper_STH_pct']:.5f}")
        if args.check:
            print("Numerical checks passed")


if __name__ == "__main__":
    main()
