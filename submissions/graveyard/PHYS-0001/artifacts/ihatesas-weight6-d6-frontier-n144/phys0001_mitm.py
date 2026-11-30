#!/usr/bin/env python3
"""Exact (k, d) frontier of the weight-6 bivariate-bicycle family.

For every weight-3 A and weight-3 B at a given (l, m) we compute k exactly by
GF(2) rank, then the exact distance up to W by meet-in-the-middle over supports
(any weight-w vector splits into <= ceil(w/2) and <= floor(w/2) parts, so
tables of C(n, ceil(w/2)) supports are complete).

This mirrors verifiers/phys-0001-qldpc/verify.py (same MITM idea); the final
candidate is re-checked with the official verifier.
"""
from __future__ import annotations

import itertools
import json
import sys
import time

import bb_search as bs

SPEC_MIN_RATE = 0.15


def columns(check_rows, n):
    cols = [0] * n
    for r, row in enumerate(check_rows):
        while row:
            low = row & -row
            c = low.bit_length() - 1
            cols[c] |= 1 << r
            row ^= low
    return cols


def reduce_vec(v, basis):
    while v:
        lead = v.bit_length() - 1
        if lead not in basis:
            return v
        v ^= basis[lead]
    return 0


def min_weight_upto(check_rows, stab_rows, n, W):
    """Exact minimum weight of a logical if it is <= W, else None."""
    cols = columns(check_rows, n)
    stab = bs.echelon(stab_rows)
    maxhalf = (W + 1) // 2
    tables = []
    for a in range(maxhalf + 1):
        t = {}
        for support in itertools.combinations(range(n), a):
            syn = 0
            mask = 0
            for c in support:
                syn ^= cols[c]
                mask |= 1 << c
            t.setdefault(syn, []).append(mask)
        tables.append(t)
    for w in range(1, W + 1):
        for a in range(0, w + 1):
            b = w - a
            if a > maxhalf or b > maxhalf:
                continue
            ta, tb = tables[a], tables[b]
            for syn, xs in ta.items():
                ys = tb.get(syn)
                if not ys:
                    continue
                for x in xs:
                    for y in ys:
                        z = x | y
                        if z.bit_count() == w and reduce_vec(z, stab):
                            return w
    return None


def distance_upto(HX, HZ, n, W):
    dx = min_weight_upto(HZ, HX, n, W)  # Z-logicals
    dz = min_weight_upto(HX, HZ, n, W)  # X-logicals
    vals = [d for d in (dx, dz) if d is not None]
    return min(vals) if vals else None


def sweep(l, m, W, min_k):
    n = 2 * l * m
    As = list(bs.terms_for(l, m))
    Bs = list(bs.terms_for_B(l, m))
    results = []
    t0 = time.time()
    tested = 0
    for A in As:
        for B in Bs:
            k = bs.k_of(l, m, A, B)
            if k < min_k:
                continue
            tested += 1
            HX, HZ = bs.build_code(l, m, A, B)
            d = distance_upto(HX, HZ, n, W)
            results.append({"k": k, "d": d, "A": A, "B": B})
            print(f"  n={n} k={k} d={d} ({time.time() - t0:.1f}s)", flush=True)
    return results


def main():
    shapes = [(6, 6, 6, 12), (9, 5, 6, 14), (9, 6, 6, 17), (12, 6, 6, 32)]
    all_results = {}
    for l, m, W, min_k in shapes:
        n = 2 * l * m
        print(f"=== {l}x{m} n={n} W={W} min_k={min_k} ===", flush=True)
        res = sweep(l, m, W, min_k)
        front = {}
        for r in res:
            d = r["d"] if r["d"] is not None else f">{W}"
            key = str(d)
            front.setdefault(key, []).append(r["k"])
        summary = {d: max(ks) for d, ks in front.items()}
        best = max(res, key=lambda r: (r["d"] or 0, r["k"]))
        all_results[f"{l}x{m}"] = {
            "n": n, "max_d_by_k": summary, "best": best,
            "num_tested": len(res),
        }
        print(f"SUMMARY n={n}: max k per exact d -> {summary}; best={best['k'], best['d']}", flush=True)
        json.dump(all_results, open("bb_frontier.json", "w"), indent=1)
    return 0


if __name__ == "__main__":
    sys.exit(main())
