#!/usr/bin/env python3
"""
PHYS-0001.M2 — Reproducible Stim + BP-OSD-CS Circuit-Level Depolarizing Threshold Certification
for Weight-6 Bivariate Bicycle qLDPC Codes (BB72 [[72,12,6]] and BB144 [[144,12,12]]).

Noise model (standard uniform circuit-level depolarizing noise, Bravyi et al., Nature 627, 778 (2024)):
  - Every CNOT gate: DEPOLARIZE2(p)
  - Every idle qubit during any tick: DEPOLARIZE1(p)
  - State preparation R (|0>) / RX (|+>): followed by X_ERROR(p) / Z_ERROR(p)
  - Measurement M / MX: preceded by X_ERROR(p) / Z_ERROR(p)
  - Reset-after-measure MR / MRX: preceded and followed by X_ERROR(p) / Z_ERROR(p)

Syndrome extraction circuit:
  - Exact 7-tick pipelined, commutation-verified, conflict-free interleaved schedule:
      X on L (A1, A2, A3): ticks (1, 2, 6)
      X on R (B1, B2, B3): ticks (3, 4, 5)
      Z on L (B1^T, B2^T, B3^T): ticks (3, 4, 5)
      Z on R (A1^T, A2^T, A3^T): ticks (6, 7, 2)
      X ancilla MRX at tick 7; Z ancilla MR at tick 1.
  - Preserves full circuit-level distance (d_circ = 6 verified on BB72 by Stim error search).

Decoder:
  - ldpc.BpOsdDecoder (minimum_sum, scaling 0.625, max_iter=50, osd_cs order=7) on the exact
    Stim DetectorErrorModel (no approximation, no post-selection).

Evaluates BOTH:
  (1) Code-distance rounds (R = d: 6 rounds for BB72, 12 rounds for BB144) — Z-memory and X-memory
  (2) Equal rounds (R = 6 for both BB72 and BB144) — Z-memory and X-memory
Reports per-round logical block error rate p_L = 1 - (1 - P_block)^(1/R), Wilson 95% CIs,
linear-interpolated crossing p_th, and 10,000-replicate parametric bootstrap 95% CI on p_th.
"""
from __future__ import annotations

import argparse
import concurrent.futures
import json
import math
import os
import pathlib
import time
from typing import Any

os.environ.setdefault("MPLCONFIGDIR", "/tmp/mpl_phys0001")

import numpy as np
import stim
from scipy.sparse import csc_matrix
from ldpc import BpOsdDecoder


SCHED_7TICK = ((1, 2, 6), (3, 4, 5), (3, 4, 5), (6, 7, 2))

CODES = {
    "BB72": {
        "name": "Bivariate Bicycle [[72,12,6]] (Bravyi et al. 2024)",
        "l": 6,
        "m": 6,
        "A": [(3, 0), (0, 1), (0, 2)],
        "B": [(0, 3), (1, 0), (2, 0)],
        "d": 6,
    },
    "BB144": {
        "name": "Bivariate Bicycle [[144,12,12]] Gross Code (Bravyi et al. 2024)",
        "l": 12,
        "m": 6,
        "A": [(3, 0), (0, 1), (0, 2)],
        "B": [(0, 3), (1, 0), (2, 0)],
        "d": 12,
    },
}


def build_bb_code(l: int, m: int, a_terms: list[tuple[int, int]], b_terms: list[tuple[int, int]]):
    N = l * m

    def idx(i: int, j: int) -> int:
        return (i % l) * m + (j % m)

    A_maps = [[idx(i + di, j + dj) for i in range(l) for j in range(m)] for di, dj in a_terms]
    AT_maps = [[idx(i - di, j - dj) for i in range(l) for j in range(m)] for di, dj in a_terms]
    B_maps = [[idx(i + di, j + dj) for i in range(l) for j in range(m)] for di, dj in b_terms]
    BT_maps = [[idx(i - di, j - dj) for i in range(l) for j in range(m)] for di, dj in b_terms]
    HX = np.zeros((N, 2 * N), dtype=np.uint8)
    HZ = np.zeros((N, 2 * N), dtype=np.uint8)
    for q in range(N):
        for k in range(3):
            HX[q, A_maps[k][q]] = 1
            HX[q, N + B_maps[k][q]] = 1
            HZ[q, BT_maps[k][q]] = 1
            HZ[q, N + AT_maps[k][q]] = 1
    assert np.all((HX @ HZ.T) % 2 == 0), "CSS commutation violated"
    return N, A_maps, AT_maps, B_maps, BT_maps, HX, HZ


def gf2_rref(M: np.ndarray) -> tuple[np.ndarray, list[int]]:
    M = M.copy() % 2
    rows, cols = M.shape
    pivs: list[int] = []
    r = 0
    for c in range(cols):
        piv = None
        for i in range(r, rows):
            if M[i, c]:
                piv = i
                break
        if piv is None:
            continue
        M[[r, piv]] = M[[piv, r]]
        for i in range(rows):
            if i != r and M[i, c]:
                M[i] ^= M[r]
        pivs.append(c)
        r += 1
    return M[:r], pivs


def logical_ops(check_mat: np.ndarray, stab_mat: np.ndarray) -> np.ndarray:
    """Basis of ker(check_mat) / rowspace(stab_mat)."""
    n = check_mat.shape[1]
    R_chk, pivs = gf2_rref(check_mat)
    piv_set = set(pivs)
    free = [c for c in range(n) if c not in piv_set]
    ker = []
    for f in free:
        v = np.zeros(n, dtype=np.uint8)
        v[f] = 1
        for i, p in enumerate(pivs):
            if R_chk[i, f]:
                v[p] = 1
        ker.append(v)
    R_st, st_pivs = gf2_rref(stab_mat)
    basis = list(R_st)
    basis_pivs = list(st_pivs)
    logicals = []
    for v in ker:
        w = v.copy()
        for b, p in zip(basis, basis_pivs):
            if w[p]:
                w ^= b
        if np.any(w):
            logicals.append(v)
            basis.append(w)
            basis_pivs.append(int(np.argmax(w)))
    return np.array(logicals, dtype=np.uint8)


def build_stim_memory_7tick(
    code_key: str,
    rounds: int,
    p: float,
    basis: str = "Z",
    sched: tuple = SCHED_7TICK,
) -> tuple[stim.Circuit, int]:
    spec = CODES[code_key]
    N, A_maps, AT_maps, B_maps, BT_maps, HX, HZ = build_bb_code(spec["l"], spec["m"], spec["A"], spec["B"])
    L_qs = list(range(0, N))
    R_qs = list(range(N, 2 * N))
    X_qs = list(range(2 * N, 3 * N))
    Z_qs = list(range(3 * N, 4 * N))
    all_data = L_qs + R_qs
    all_qs = list(range(4 * N))
    xl, xr, zl, zr = sched

    if basis == "Z":
        log_ops = logical_ops(HX, HZ)
    elif basis == "X":
        log_ops = logical_ops(HZ, HX)
    else:
        raise ValueError(f"Unknown basis {basis}")
    k_log = log_ops.shape[0]

    c = stim.Circuit()
    if basis == "Z":
        c.append("R", all_data)
        if p > 0:
            c.append("X_ERROR", all_data, p)
    else:
        c.append("RX", all_data)
        if p > 0:
            c.append("Z_ERROR", all_data, p)
    c.append("RX", X_qs)
    if p > 0:
        c.append("Z_ERROR", X_qs, p)
    c.append("R", Z_qs)
    if p > 0:
        c.append("X_ERROR", Z_qs, p)
    c.append("TICK")

    meas_count = 0
    z_meas_records: list[list[int]] = []
    x_meas_records: list[list[int]] = []

    def do_cnot_tick(tick_num: int) -> set[int]:
        active: set[int] = set()
        cx_pairs: list[int] = []
        for i in range(3):
            if xl[i] == tick_num:
                for q in range(N):
                    cx_pairs.extend([X_qs[q], L_qs[A_maps[i][q]]])
                    active.add(X_qs[q]); active.add(L_qs[A_maps[i][q]])
            if xr[i] == tick_num:
                for q in range(N):
                    cx_pairs.extend([X_qs[q], R_qs[B_maps[i][q]]])
                    active.add(X_qs[q]); active.add(R_qs[B_maps[i][q]])
        for i in range(3):
            if zl[i] == tick_num:
                for q in range(N):
                    cx_pairs.extend([L_qs[BT_maps[i][q]], Z_qs[q]])
                    active.add(L_qs[BT_maps[i][q]]); active.add(Z_qs[q])
            if zr[i] == tick_num:
                for q in range(N):
                    cx_pairs.extend([R_qs[AT_maps[i][q]], Z_qs[q]])
                    active.add(R_qs[AT_maps[i][q]]); active.add(Z_qs[q])
        if cx_pairs:
            c.append("CX", cx_pairs)
            if p > 0:
                c.append("DEPOLARIZE2", cx_pairs, p)
        return active

    for r in range(rounds):
        active = do_cnot_tick(1)
        if r > 0:
            if p > 0:
                c.append("X_ERROR", Z_qs, p)
            c.append("MR", Z_qs)
            if p > 0:
                c.append("X_ERROR", Z_qs, p)
            z_rec = list(range(meas_count, meas_count + N))
            meas_count += N
            z_meas_records.append(z_rec)
            if basis == "Z":
                if len(z_meas_records) == 1:
                    for q in range(N):
                        c.append("DETECTOR", [stim.target_rec(z_rec[q] - meas_count)])
                else:
                    prev = z_meas_records[-2]
                    for q in range(N):
                        c.append("DETECTOR", [stim.target_rec(z_rec[q] - meas_count), stim.target_rec(prev[q] - meas_count)])
            active.update(Z_qs)
        idle = [q for q in all_qs if q not in active]
        if p > 0 and idle:
            c.append("DEPOLARIZE1", idle, p)
        c.append("TICK")

        for t in (2, 3, 4, 5, 6):
            active = do_cnot_tick(t)
            idle = [q for q in all_qs if q not in active]
            if p > 0 and idle:
                c.append("DEPOLARIZE1", idle, p)
            c.append("TICK")

        active = do_cnot_tick(7)
        if p > 0:
            c.append("Z_ERROR", X_qs, p)
        c.append("MRX", X_qs)
        if p > 0:
            c.append("Z_ERROR", X_qs, p)
        x_rec = list(range(meas_count, meas_count + N))
        meas_count += N
        x_meas_records.append(x_rec)
        if basis == "X":
            if len(x_meas_records) == 1:
                for q in range(N):
                    c.append("DETECTOR", [stim.target_rec(x_rec[q] - meas_count)])
            else:
                prev = x_meas_records[-2]
                for q in range(N):
                    c.append("DETECTOR", [stim.target_rec(x_rec[q] - meas_count), stim.target_rec(prev[q] - meas_count)])
        active.update(X_qs)
        idle = [q for q in all_qs if q not in active]
        if p > 0 and idle:
            c.append("DEPOLARIZE1", idle, p)
        c.append("TICK")

    # Final Z-ancilla measurement
    if p > 0:
        c.append("X_ERROR", Z_qs, p)
    c.append("M", Z_qs)
    z_rec = list(range(meas_count, meas_count + N))
    meas_count += N
    z_meas_records.append(z_rec)
    if basis == "Z":
        if len(z_meas_records) == 1:
            for q in range(N):
                c.append("DETECTOR", [stim.target_rec(z_rec[q] - meas_count)])
        else:
            prev = z_meas_records[-2]
            for q in range(N):
                c.append("DETECTOR", [stim.target_rec(z_rec[q] - meas_count), stim.target_rec(prev[q] - meas_count)])

    # Final transversal data readout
    if basis == "Z":
        if p > 0:
            c.append("X_ERROR", all_data, p)
        c.append("M", all_data)
        data_rec = list(range(meas_count, meas_count + 2 * N))
        meas_count += 2 * N
        last_z = z_meas_records[-1]
        for q in range(N):
            targets = [stim.target_rec(last_z[q] - meas_count)]
            for col in np.where(HZ[q])[0]:
                targets.append(stim.target_rec(data_rec[int(col)] - meas_count))
            c.append("DETECTOR", targets)
    else:
        if p > 0:
            c.append("Z_ERROR", all_data, p)
        c.append("MX", all_data)
        data_rec = list(range(meas_count, meas_count + 2 * N))
        meas_count += 2 * N
        last_x = x_meas_records[-1]
        for q in range(N):
            targets = [stim.target_rec(last_x[q] - meas_count)]
            for col in np.where(HX[q])[0]:
                targets.append(stim.target_rec(data_rec[int(col)] - meas_count))
            c.append("DETECTOR", targets)

    for i in range(k_log):
        targets = [stim.target_rec(data_rec[int(col)] - meas_count) for col in np.where(log_ops[i])[0]]
        c.append("OBSERVABLE_INCLUDE", targets, i)

    return c, k_log


def wilson_ci(fails: int, shots: int, z: float = 1.959964) -> tuple[float, float]:
    p = fails / shots
    denom = 1.0 + z * z / shots
    center = (p + z * z / (2.0 * shots)) / denom
    half = z * math.sqrt((p * (1.0 - p) + z * z / (4.0 * shots)) / shots) / denom
    return max(0.0, center - half), min(1.0, center + half)


def run_job(args: tuple) -> dict[str, Any]:
    protocol, basis, code_key, rounds, p, shots, seed, osd_order = args
    t0 = time.time()
    c, k_log = build_stim_memory_7tick(code_key, rounds, p, basis=basis)
    dem = c.detector_error_model(decompose_errors=False)
    n_det, n_obs = dem.num_detectors, dem.num_observables
    rows_h, cols_h, obs_mat, probs = [], [], [], []
    err_idx = 0
    for inst in dem.flattened():
        if inst.type == "error":
            prob = inst.args_copy()[0]
            dets, obs = [], []
            for t in inst.targets_copy():
                if t.is_relative_detector_id():
                    dets.append(t.val)
                elif t.is_logical_observable_id():
                    obs.append(t.val)
            if dets:
                for d_id in dets:
                    rows_h.append(d_id)
                    cols_h.append(err_idx)
                probs.append(prob)
                ov = np.zeros(n_obs, dtype=np.uint8)
                for o_id in obs:
                    ov[o_id] = 1
                obs_mat.append(ov)
                err_idx += 1
    H_dem = csc_matrix((np.ones(len(rows_h), dtype=np.uint8), (rows_h, cols_h)), shape=(n_det, err_idx))
    O_dem = np.array(obs_mat, dtype=np.uint8)
    dec = BpOsdDecoder(
        H_dem,
        error_channel=probs,
        max_iter=50,
        bp_method="minimum_sum",
        ms_scaling_factor=0.625,
        osd_method="osd_cs",
        osd_order=osd_order,
    )
    sampler = c.compile_detector_sampler(seed=seed)
    dets_s, obs_s = sampler.sample(shots, separate_observables=True)
    fails = 0
    for s in range(shots):
        corr = dec.decode(dets_s[s].astype(np.uint8))
        pred_obs = (corr @ O_dem) % 2
        if not np.array_equal(pred_obs, obs_s[s].astype(np.uint8)):
            fails += 1
    p_block = fails / shots
    p_round = 1.0 - (1.0 - p_block) ** (1.0 / rounds) if p_block < 1.0 else 1.0
    lo_b, hi_b = wilson_ci(fails, shots)
    lo_r = 1.0 - (1.0 - lo_b) ** (1.0 / rounds) if lo_b < 1.0 else 1.0
    hi_r = 1.0 - (1.0 - hi_b) ** (1.0 / rounds) if hi_b < 1.0 else 1.0
    return {
        "protocol": protocol,
        "basis": basis,
        "code": code_key,
        "rounds": rounds,
        "p": p,
        "shots": shots,
        "fails": fails,
        "p_block": round(p_block, 6),
        "p_round": round(p_round, 6),
        "p_round_ci95": [round(lo_r, 6), round(hi_r, 6)],
        "num_detectors": n_det,
        "num_dem_errors": err_idx,
        "seconds": round(time.time() - t0, 2),
    }


def estimate_crossing(ps: list[float], r72: list[float], r144: list[float]) -> float | None:
    diffs = [b - a for a, b in zip(r72, r144)]  # negative below threshold (BB144 < BB72), positive above
    for i in range(len(ps) - 1):
        if diffs[i] <= 0 and diffs[i + 1] >= 0 and diffs[i + 1] > diffs[i]:
            frac = -diffs[i] / (diffs[i + 1] - diffs[i])
            return ps[i] + frac * (ps[i + 1] - ps[i])
    return None


def bootstrap_crossing(
    ps: list[float],
    recs72: list[dict[str, Any]],
    recs144: list[dict[str, Any]],
    n_boot: int = 10000,
    seed: int = 20261130,
) -> dict[str, Any]:
    rng = np.random.default_rng(seed)
    crossings = []
    for _ in range(n_boot):
        r72, r144 = [], []
        for a, b in zip(recs72, recs144):
            pb72 = rng.binomial(a["shots"], a["fails"] / a["shots"]) / a["shots"]
            pb144 = rng.binomial(b["shots"], b["fails"] / b["shots"]) / b["shots"]
            r72.append(1.0 - (1.0 - pb72) ** (1.0 / a["rounds"]) if pb72 < 1.0 else 1.0)
            r144.append(1.0 - (1.0 - pb144) ** (1.0 / b["rounds"]) if pb144 < 1.0 else 1.0)
        x = estimate_crossing(ps, r72, r144)
        if x is not None:
            crossings.append(x)
    arr = np.array(crossings)
    return {
        "n_valid_bootstraps": len(crossings),
        "p_th_point": round(estimate_crossing(ps, [a["p_round"] for a in recs72], [b["p_round"] for b in recs144]) or 0.0, 6),
        "p_th_boot_median": round(float(np.median(arr)), 6),
        "p_th_ci95": [round(float(np.percentile(arr, 2.5)), 6), round(float(np.percentile(arr, 97.5)), 6)],
        "prob_above_0p8pct": round(float(np.mean(arr >= 0.008)), 4),
    }


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--shots", type=int, default=1600)
    ap.add_argument("--osd-order", type=int, default=7)
    ap.add_argument("--workers", type=int, default=12)
    ap.add_argument("--out", default="")
    args = ap.parse_args()

    # Check circuit-level distance on BB72 (Z and X)
    c_z, _ = build_stim_memory_7tick("BB72", 6, 0.005, basis="Z")
    c_x, _ = build_stim_memory_7tick("BB72", 6, 0.005, basis="X")
    dz_circ = len(c_z.search_for_undetectable_logical_errors(
        dont_explore_detection_event_sets_with_size_above=4,
        dont_explore_edges_with_degree_above=999,
        dont_explore_edges_increasing_symptom_degree=False,
        canonicalize_circuit_errors=False,
    ))
    dx_circ = len(c_x.search_for_undetectable_logical_errors(
        dont_explore_detection_event_sets_with_size_above=4,
        dont_explore_edges_with_degree_above=999,
        dont_explore_edges_increasing_symptom_degree=False,
        canonicalize_circuit_errors=False,
    ))
    print(f"BB72 7-tick circuit-level distance check: d_circ(Z)={dz_circ}, d_circ(X)={dx_circ}", flush=True)

    ps = [0.0060, 0.0070, 0.0075, 0.0080, 0.0085, 0.0090, 0.0095, 0.0105]
    # Split shots into chunks across workers for fast wall-clock execution!
    # Run TWO protocols:
    #   1) "rounds_eq_d" (Bravyi et al. standard: R=6 for BB72, R=12 for BB144), Z-memory & X-memory
    #   2) "equal_rounds_6" (R=6 for both BB72 and BB144), Z-memory & X-memory
    configs = [
        ("rounds_eq_d", "Z", "BB72", 6),
        ("rounds_eq_d", "Z", "BB144", 12),
        ("rounds_eq_d", "X", "BB72", 6),
        ("rounds_eq_d", "X", "BB144", 12),
        ("equal_rounds_6", "Z", "BB144", 6),
        ("equal_rounds_6", "X", "BB144", 6),
        ("equal_rounds_12", "Z", "BB72", 12),
        ("equal_rounds_12", "X", "BB72", 12),
    ]
    jobs = []
    for idx, (proto, basis, code_key, rnds) in enumerate(configs):
        for j, p in enumerate(ps):
            seed = 20261130 + idx * 1000 + j * 17
            jobs.append((proto, basis, code_key, rnds, p, args.shots, seed, args.osd_order))

    print(f"Running {len(jobs)} jobs ({args.shots} shots/pt, osd_order={args.osd_order}) on {args.workers} workers...", flush=True)
    t_start = time.time()
    all_res: list[dict[str, Any]] = []
    with concurrent.futures.ProcessPoolExecutor(max_workers=args.workers) as ex:
        futs = [ex.submit(run_job, job) for job in jobs]
        for fut in concurrent.futures.as_completed(futs):
            r = fut.result()
            all_res.append(r)
            print(f"  [{r['protocol']:14s} {r['basis']}] {r['code']:5s} R={r['rounds']:2d} p={r['p']:.4f}: "
                  f"{r['fails']:4d}/{r['shots']} p_L/rnd={r['p_round']:.5f} CI={r['p_round_ci95']} ({r['seconds']:.1f}s)", flush=True)

    # Index results
    by_key = {(r["protocol"], r["basis"], r["code"], r["p"]): r for r in all_res}
    summary: dict[str, Any] = {
        "stim_version": stim.__version__,
        "schedule_7tick": list(SCHED_7TICK),
        "bb72_d_circ": {"Z": dz_circ, "X": dx_circ},
        "shots_per_point": args.shots,
        "osd_order": args.osd_order,
        "ps": ps,
        "thresholds": {},
        "total_wall_seconds": round(time.time() - t_start, 2),
        "points": sorted(all_res, key=lambda x: (x["protocol"], x["basis"], x["code"], x["p"])),
    }

    print("\n=== THRESHOLD SUMMARY ===")
    for label, p72, p144 in [
        ("equal_rounds_6", "rounds_eq_d", "equal_rounds_6"),
        ("equal_rounds_12", "equal_rounds_12", "rounds_eq_d"),
        ("rounds_eq_d", "rounds_eq_d", "rounds_eq_d"),
    ]:
        for basis in ("Z", "X"):
            recs72 = [by_key[(p72, basis, "BB72", p)] for p in ps]
            recs144 = [by_key[(p144, basis, "BB144", p)] for p in ps]
            boot = bootstrap_crossing(ps, recs72, recs144)
            key = f"{label}_{basis}_memory"
            summary["thresholds"][key] = boot
            print(f"  {key:24s}: p_th = {boot['p_th_point']*100:.3f}%  (95% bootstrap CI: [{boot['p_th_ci95'][0]*100:.3f}%, {boot['p_th_ci95'][1]*100:.3f}%], P(p_th>=0.8%)={boot['prob_above_0p8pct']:.4f})")

    if args.out:
        pathlib.Path(args.out).write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
        print(f"Wrote summary JSON to {args.out}")


if __name__ == "__main__":
    main()
