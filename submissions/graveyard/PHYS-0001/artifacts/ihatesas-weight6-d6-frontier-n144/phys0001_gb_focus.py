#!/usr/bin/env python3
"""Focused GB search: distance-test every code in the rate-qualified classes.

For a given l we group all normalized trinomials by their divisor class, keep the
classes whose pairwise gcd gives k = 2 deg gcd >= ceil(0.15 * 2l), and then test
all (a, b) pairs inside those classes with several relative shifts of b.  k is
always recomputed by exact GF(2) rank, not taken from the gcd formula.

Run: python gb_focus.py --l 45 --shifts 4
"""
from __future__ import annotations

import argparse
import itertools
import json

import bb_frontier as bf
import gb_search as gb


def rank(rows):
    return len(bf.bs.echelon(rows))


def k_by_rank(l, a, b):
    HX, HZ = gb.build_gb(l, a, b)
    return 2 * l - rank(HX) - rank(HZ), HX, HZ


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--l", type=int, required=True)
    ap.add_argument("--shifts", type=int, default=4)
    ap.add_argument("--max-w", type=int, default=6)
    ap.add_argument("--json", default="")
    args = ap.parse_args()
    l = args.l
    n = 2 * l
    min_k = -(-0.15 * n // 1)
    facs = gb.factor_list(l)
    by = {}
    for p, q in itertools.combinations(range(1, l), 2):
        poly = 1 | (1 << p) | (1 << q)
        by.setdefault(gb.mask_of(poly, facs), []).append(poly)
    classes = []
    for m, lst in by.items():
        gd = sum(facs[j][1] for j in range(len(facs)) if (m >> j) & 1)
        if 2 * gd >= min_k:
            classes.append((2 * gd, m, lst))
    classes.sort(reverse=True)
    print(f"l={l} n={n} min_k={min_k}: classes " +
          ", ".join(f"k={k}(size {len(lst)})" for k, _, lst in classes), flush=True)

    best = []
    tested = 0
    for ka, ma, la in classes:
        for kb, mb, lb in classes:
            if min(ka, kb) < min_k:
                continue
            for a in la[:12]:
                for b in lb[:12]:
                    for s in range(args.shifts):
                        bb = gb.shift(b, s * (l // max(1, args.shifts)), l)
                        k, HX, HZ = k_by_rank(l, a, bb)
                        if k < min_k:
                            continue
                        tested += 1
                        d = bf.distance_upto(HX, HZ, n, args.max_w)
                        best.append({"k": k, "d": d, "a": a, "b": bb})
                        if d is not None and d >= 6:
                            print(f"  FOUND [[{n},{k},{d}]] a={a} b={bb}", flush=True)
    best_nonnull = [x for x in best if x["d"]]
    best_nonnull.sort(key=lambda x: (x["d"], x["k"]), reverse=True)
    print(f"tested {tested} codes; top:")
    for x in best_nonnull[:10]:
        print(f"  [[{n},{x['k']},{x['d']}]]  a={x['a']} b={x['b']}")
    if args.json:
        with open(args.json, "w", encoding="utf-8") as fh:
            json.dump({"l": l, "n": n, "tested": tested, "top": best_nonnull[:20]}, fh, indent=1)
        print(f"wrote {args.json}")


if __name__ == "__main__":
    main()
