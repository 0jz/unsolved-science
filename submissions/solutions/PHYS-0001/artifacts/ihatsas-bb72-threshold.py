#!/usr/bin/env python3
"""
Circuit-level depolarizing Monte Carlo for bivariate bicycle (BB) qLDPC codes.

Reproduces the PHYS-0001.M2 style measurement: build the code, extract its
syndrome with a depth-6 edge-coloured CNOT schedule, add circuit-level
depolarizing noise, sample with Stim and decode the detector error model with
belief propagation + ordered-statistics decoding (BP+OSD, ldpc).

Usage:
  python bb_threshold.py code  --l 6 --m 6                 # GF(2) check of the code
  python bb_threshold.py sim   --l 6 --m 6 --p 0.001 --shots 200 --rounds 6
  python bb_threshold.py sweep --l 6 --m 6 --shots 2000
"""
from __future__ import annotations

import argparse
import itertools
import json
import math
import time

import ldpc
import numpy as np
import stim


# --------------------------------------------------------------------------
# code construction
# --------------------------------------------------------------------------
def shift_terms(terms, l, m):
    """Sum of monomials x^a y^b as an l*m x l*m permutation matrix (row = check site)."""
    N = l * m
    M = np.zeros((N, N), dtype=np.uint8)
    for a, b in terms:
        for i in range(l):
            for j in range(m):
                r = i * m + j
                c = ((i + a) % l) * m + ((j + b) % m)
                M[r, c] ^= 1
    return M


def bb_code(l, m, A_terms, B_terms):
    """H_X = [A|B], H_Z = [B^T|A^T]."""
    A = shift_terms(A_terms, l, m)
    B = shift_terms(B_terms, l, m)
    HX = np.hstack([A, B]).astype(np.uint8)
    HZ = np.hstack([B.T, A.T]).astype(np.uint8)
    return HX, HZ


BB72 = dict(l=6, m=6, A=[(3, 0), (0, 1), (0, 2)], B=[(0, 3), (1, 0), (2, 0)])
# [[144,12,12]] "gross" code: l=m=12, A = x^3+y+y^2, B = y^3+x+x^2
BB144 = dict(l=12, m=12, A=[(3, 0), (0, 1), (0, 2)], B=[(0, 3), (1, 0), (2, 0)])


# --------------------------------------------------------------------------
# GF(2) helpers
# --------------------------------------------------------------------------
def rows_to_ints(H):
    return [sum(1 << i for i, v in enumerate(row) if v) for row in H]


def echelon(vectors):
    basis = {}
    for v in vectors:
        while v:
            lead = v.bit_length() - 1
            if lead in basis:
                v ^= basis[lead]
            else:
                basis[lead] = v
                break
    return basis


def reduce_vec(v, basis):
    while v:
        lead = v.bit_length() - 1
        if lead not in basis:
            return v
        v ^= basis[lead]
    return 0


def nullspace(rows, n):
    piv_rows = []
    for r in rows:
        for col, pr in piv_rows:
            if (r >> col) & 1:
                r ^= pr
        if r:
            col = (r & -r).bit_length() - 1
            piv_rows = [(c, pr ^ r if (pr >> col) & 1 else pr) for c, pr in piv_rows]
            piv_rows.append((col, r))
    pivots = {c for c, _ in piv_rows}
    out = []
    for free in range(n):
        if free in pivots:
            continue
        x = 1 << free
        for col, pr in piv_rows:
            if (pr >> free) & 1:
                x |= 1 << col
        out.append(x)
    return out


def code_report(HX, HZ):
    n = HX.shape[1]
    hx, hz = rows_to_ints(HX), rows_to_ints(HZ)
    viol = sum(1 for a in hx for b in hz if (a & b).bit_count() % 2)
    rx, rz = len(echelon(hx)), len(echelon(hz))
    return dict(n=n, k=n - rx - rz, rank_HX=rx, rank_HZ=rz,
                commutation_violations=viol,
                max_weight=int(max(HX.sum(1).max(), HZ.sum(1).max())),
                max_degree=int(max(HX.sum(0).max(), HZ.sum(0).max())))


def distance_certificate(HX, HZ, W):
    """Prove no logical operator of weight <= W by meet-in-the-middle on syndromes.

    Returns (found_weight, evidence) where found_weight is the smallest weight of a
    logical operator found with weight <= W (or None if none exists).
    """
    n = HX.shape[1]
    hz, hx = rows_to_ints(HZ), rows_to_ints(HX)

    def min_logical(check_rows, stab_rows, limit):
        """Smallest weight <= limit of x with check_rows . x = 0 and x not in span(stab_rows).

        Meet in the middle: x = a + b with the same syndrome, |a| <= ceil(limit/2),
        |b| <= floor(limit/2). Every candidate of weight <= limit is covered.
        """
        col = [sum(1 << r for r, row in enumerate(check_rows) if (row >> c) & 1) for c in range(n)]
        stab = echelon(stab_rows)
        a_max, b_max = (limit + 1) // 2, limit // 2
        table = {}
        for k in range(a_max + 1):
            for support in itertools.combinations(range(n), k):
                syn = 0
                x = 0
                for c in support:
                    syn ^= col[c]
                    x |= 1 << c
                table.setdefault(syn, []).append(x)
        best = None
        for k in range(b_max + 1):
            for support in itertools.combinations(range(n), k):
                syn = 0
                y = 0
                for c in support:
                    syn ^= col[c]
                    y |= 1 << c
                for x in table.get(syn, ()):
                    z = x ^ y
                    if z and reduce_vec(z, stab):
                        w = z.bit_count()
                        if best is None or w < best:
                            best = w
        return best

    dx = min_logical(hz, hx, W)
    dz = min_logical(hx, hz, W)
    cands = [d for d in (dx, dz) if d is not None]
    return (min(cands) if cands else None), dict(dX_within=dx, dZ_within=dz)


# --------------------------------------------------------------------------
# depth-6 syndrome extraction schedule: 6-edge-colouring of the joint Tanner graph
# --------------------------------------------------------------------------
def edge_layers(HX, HZ):
    """Colour the joint (checks, data) Tanner graph; every vertex has degree 6."""
    nx, nz = HX.shape[0], HZ.shape[0]
    data = list(range(HX.shape[1]))
    checks = [("X", i) for i in range(nx)] + [("Z", i) for i in range(nz)]
    edges = []
    for i in range(nx):
        for q in np.nonzero(HX[i])[0]:
            edges.append((("X", i), int(q)))
    for i in range(nz):
        for q in np.nonzero(HZ[i])[0]:
            edges.append((("Z", i), int(q)))

    adj = {c: [] for c in checks}
    for c, q in edges:
        adj[c].append(q)

    layers = []
    remaining = {c: list(v) for c, v in adj.items()}
    for _ in range(max(len(v) for v in adj.values())):
        mt = {}  # data -> check

        def try_augment(c, seen):
            for q in remaining[c]:
                if q in seen:
                    continue
                seen.add(q)
                if q not in mt or try_augment(mt[q], seen):
                    mt[q] = c
                    return True
            return False

        for c in checks:
            if remaining[c]:
                try_augment(c, set())
        match = {c: q for q, c in mt.items()}
        if not match:
            break
        layers.append(list(match.items()))
        for c, q in match.items():
            remaining[c].remove(q)
    leftover = [c for c, v in remaining.items() if v]
    if leftover:
        raise RuntimeError(f"could not schedule {len(leftover)} checks in depth 6")
    return layers


# --------------------------------------------------------------------------
# circuit
# --------------------------------------------------------------------------
def logical_ops(HX, HZ):
    """Basis of logical Z operators: ker(H_X) modulo row(H_Z)."""
    n = HX.shape[1]
    ker = nullspace(rows_to_ints(HX), n)
    cur = list(rows_to_ints(HZ))
    rank_cur = len(echelon(cur))
    out = []
    for v in ker:
        trial = cur + [v]
        r = len(echelon(trial))
        if r > rank_cur:
            out.append(v)
            cur, rank_cur = trial, r
    return out


def build_memory_circuit(HX, HZ, p, rounds, basis="Z"):
    n = HX.shape[1]
    nx, nz = HX.shape[0], HZ.shape[0]
    layers = edge_layers(HX, HZ)
    xanc = list(range(n, n + nx))
    zanc = list(range(n + nx, n + nx + nz))
    data = list(range(n))

    c = stim.Circuit()
    if p > 0:
        c.append("X_ERROR", data, p) if basis == "X" else None
    if basis == "Z":
        c.append("R", data)
        if p > 0:
            c.append("X_ERROR", data, p)
    else:
        c.append("RX", data)
        if p > 0:
            c.append("Z_ERROR", data, p)

    meas_per_round = nx + nz
    for r in range(rounds):
        # phase 1: X-type checks, projected and measured before any Z-type CNOT,
        # so no partially-coupled X ancilla can leak coherence into a Z outcome
        c.append("TICK")
        c.append("R", xanc)
        c.append("H", xanc)
        if p > 0:
            c.append("DEPOLARIZE1", xanc, p)
        for layer in layers:
            cxs = [(xanc[i], q) for (kind, i), q in layer if kind == "X"]
            if not cxs:
                continue
            c.append("TICK")
            c.append("CX", [x for pair in cxs for x in pair])
            if p > 0:
                c.append("DEPOLARIZE2", [x for pair in cxs for x in pair], p)
        c.append("TICK")
        c.append("H", xanc)
        if p > 0:
            c.append("DEPOLARIZE1", xanc, p)
            c.append("X_ERROR", xanc, p)
        c.append("MR", xanc)
        # phase 2: Z-type checks
        c.append("TICK")
        c.append("R", zanc)
        if p > 0:
            c.append("X_ERROR", zanc, p)
        for layer in layers:
            czs = [(q, zanc[i]) for (kind, i), q in layer if kind == "Z"]
            if not czs:
                continue
            c.append("TICK")
            c.append("CX", [x for pair in czs for x in pair])
            if p > 0:
                c.append("DEPOLARIZE2", [x for pair in czs for x in pair], p)
        c.append("TICK")
        if p > 0:
            c.append("X_ERROR", zanc, p)
        c.append("MR", zanc)

    # final data measurement in the code basis
    c.append("TICK")
    if p > 0:
        c.append("X_ERROR", data, p) if basis == "X" else None
    if basis == "Z":
        c.append("M", data)
    else:
        c.append("MX", data)

    # ---- detectors -------------------------------------------------------
    # measurement layout: round r -> [x_0..x_{nx-1}, z_0..z_{nz-1}], then data
    nm = rounds * meas_per_round + n
    data_rec = list(range(-n, 0))  # relative to the end of the circuit

    def xrec(r, i):
        return r * meas_per_round + i - nm
    def zrec(r, i):
        return r * meas_per_round + nx + i - nm

    for r in range(rounds):
        if r > 0:
            for i in range(nx):
                c.append("DETECTOR", [stim.target_rec(xrec(r, i)), stim.target_rec(xrec(r - 1, i))])
        for i in range(nz):
            support = np.nonzero(HZ[i])[0]
            if r == 0:
                c.append("DETECTOR", [stim.target_rec(zrec(r, i))])
            else:
                c.append("DETECTOR", [stim.target_rec(zrec(r, i)), stim.target_rec(zrec(r - 1, i))])
            if r == rounds - 1:
                c.append("DETECTOR", [stim.target_rec(zrec(r, i))]
                         + [stim.target_rec(data_rec[q]) for q in support])

    logz = logical_ops(HX, HZ)
    for j, v in enumerate(logz):
        sup = [q for q in range(n) if (v >> q) & 1]
        c.append("OBSERVABLE_INCLUDE", [stim.target_rec(data_rec[q]) for q in sup], j)
    return c, logz, len(layers)


# --------------------------------------------------------------------------
# decoding
# --------------------------------------------------------------------------
def dem_matrices(circuit):
    dem = circuit.detector_error_model(decompose_errors=False)
    nd = circuit.num_detectors
    no = circuit.num_observables
    cols, priors = [], []
    for inst in dem.flattened():
        if inst.type != "error":
            continue
        p = inst.args_copy()[0]
        dets, obs = [], []
        for t in inst.targets_copy():
            if t.is_relative_detector_id():
                dets.append(t.val)
            elif t.is_logical_observable_id():
                obs.append(t.val)
        if not dets and not obs:
            continue
        cols.append((dets, obs))
        priors.append(p)
    H = np.zeros((nd, len(cols)), dtype=np.uint8)
    O = np.zeros((no, len(cols)), dtype=np.uint8)
    for j, (dets, obs) in enumerate(cols):
        for d in dets:
            H[d, j] = 1
        for o in obs:
            O[o, j] = 1
    return H, O, np.array(priors), nd, no


def _decode_job(job):
    l, m, p, rounds, shots, seed, osd_method, osd_order, max_iter = job
    HX, HZ = bb_code(l, m, BB72["A"], BB72["B"])
    circuit, logz, depth = build_memory_circuit(HX, HZ, p, rounds)
    H, O, priors, nd, no = dem_matrices(circuit)
    dec = ldpc.BpOsdDecoder(H, error_channel=list(priors), bp_method="ms",
                            max_iter=max_iter, schedule="parallel",
                            osd_method=osd_method, osd_order=osd_order)
    sampler = circuit.compile_detector_sampler(seed=seed)
    dets, obs = sampler.sample(shots, separate_observables=True)
    obs = obs.astype(np.uint8)
    fails = 0
    for s in range(shots):
        pred = np.asarray(dec.decode(dets[s].astype(np.uint8)), dtype=np.uint8)
        if np.any((O @ pred) % 2 != obs[s]):
            fails += 1
    return fails, shots


def run_point(HX, HZ, p, rounds, shots, seed=1, procs=8,
              osd_method="osd_0", osd_order=0, max_iter=20):
    l, m = BB72["l"], BB72["m"]
    circuit, logz, depth = build_memory_circuit(HX, HZ, p, rounds)
    H, O, priors, nd, no = dem_matrices(circuit)
    undetected = int(((H.sum(axis=0) == 0) & (O.sum(axis=0) > 0)).sum())
    chunks = max(1, procs)
    per = shots // chunks
    jobs = [(l, m, p, rounds, per, seed * 1000 + j, osd_method, osd_order, max_iter)
            for j in range(chunks)]
    if per * chunks < shots:
        jobs.append((l, m, p, rounds, shots - per * chunks, seed * 1000 + 999,
                     osd_method, osd_order, max_iter))
    t0 = time.time()
    import multiprocessing as mp
    with mp.Pool(min(procs, len(jobs))) as pool:
        results = pool.map(_decode_job, jobs)
    dt = time.time() - t0
    fails = sum(r[0] for r in results)
    total = sum(r[1] for r in results)
    ler = fails / total
    sigma = math.sqrt(max(ler * (1 - ler), 1e-12) / total)
    return dict(p=p, shots=total, rounds=rounds, cnnot_layers=2 * depth, nd=nd,
                n_errors=int(H.shape[1]), undetected_logicals=undetected,
                decoder=f"BP+{osd_method}(order {osd_order})", fail=fails, ler=ler,
                sigma=sigma, per_cycle=1 - (1 - ler) ** (1.0 / rounds) if ler < 1 else 1.0,
                seconds=round(dt, 1))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("mode", choices=["code", "sim", "sweep"])
    ap.add_argument("--l", type=int, default=6)
    ap.add_argument("--m", type=int, default=6)
    ap.add_argument("--p", type=float, default=1e-3)
    ap.add_argument("--shots", type=int, default=200)
    ap.add_argument("--rounds", type=int, default=0, help="0 = use d")
    ap.add_argument("--limit", type=float, default=2e-2)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--procs", type=int, default=8)
    ap.add_argument("--osd", default="osd_0")
    ap.add_argument("--osd-order", type=int, default=0)
    args = ap.parse_args()

    HX, HZ = bb_code(args.l, args.m, BB72["A"], BB72["B"])
    rep = code_report(HX, HZ)
    d, ev = distance_certificate(HX, HZ, 5)
    rep["distance_min_weight_found_le5"] = d
    rep["distance_ge_6"] = d is None
    rep["distance_evidence"] = ev
    print(json.dumps(rep, indent=2), flush=True)

    if args.mode == "code":
        return
    rounds = args.rounds or (d if d else 6)
    ps = [args.p] if args.mode == "sim" else \
        [5e-4, 1e-3, 2e-3, 3e-3, 4e-3, 5e-3, 6e-3, 8e-3, 1e-2]
    for p in ps:
        if p > args.limit:
            continue
        out = run_point(HX, HZ, p, rounds, args.shots, args.seed, args.procs,
                        args.osd, args.osd_order)
        print(json.dumps(out), flush=True)


if __name__ == "__main__":
    main()
