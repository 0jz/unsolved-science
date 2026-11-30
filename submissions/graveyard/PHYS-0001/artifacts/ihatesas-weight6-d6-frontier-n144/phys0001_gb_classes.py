#!/usr/bin/env python3
"""Generalized bicycle (GB) qLDPC search: [[2l, k, d]] with weight-6 checks.

A GB code is two circulant blocks:

    H_X = [A | B],   H_Z = [B^T | A^T],   A = a(x), B = b(x) mod x^l - 1,

with a and b trinomials (weight 3 each, so every check has weight 6).  Because
circulants commute, H_X H_Z^T = 0.  Over GF(2)[x]/(x^l - 1),

    rank(A | B) = l - deg gcd(a, b, x^l - 1),   k = 2 deg gcd(a, b, x^l - 1).

For odd l, x^l + 1 is squarefree, so every trinomial has a well defined set of
irreducible divisors, and shifts of a trinomial do not change that set.  We
therefore group all trinomials by divisor set, read k off the shared divisors,
and distance-test representatives exactly up to d = 6 (or 8) by
meet-in-the-middle over supports.

Run: python gb_search.py [--ls 45,63] [--max-tests 400]
"""
from __future__ import annotations

import argparse
import itertools
import json
import random

import sympy as sp

import bb_frontier as bf

xs = sp.symbols("x")


def factor_list(l: int):
    """Irreducible factors of x^l + 1 over GF(2) as (int polynomial, degree)."""
    _, facs = sp.factor_list(sp.Poly(xs**l + 1, xs, modulus=2))
    out = []
    for poly, mult in facs:
        coeffs = poly.all_coeffs()[::-1]
        p = sum(int(c) << i for i, c in enumerate(coeffs))
        out.append((p, poly.degree(), mult))
    return out


def pmod(a: int, b: int) -> int:
    db = b.bit_length() - 1
    while a and a.bit_length() - 1 >= db:
        a ^= b << (a.bit_length() - 1 - db)
    return a


def mask_of(p: int, factors) -> int:
    m = 0
    for i, (f, d, mult) in enumerate(factors):
        if pmod(p, f) == 0:
            m |= 1 << i
    return m


def build_gb(l: int, a: int, b: int):
    """H_X = [A|B], H_Z = [B^T|A^T] as row bitmasks over 2l qubits."""
    def circ(p):
        rows = []
        for i in range(l):
            row = 0
            q = p
            while q:
                low = q & -q
                s = low.bit_length() - 1
                row |= 1 << ((i + s) % l)
                q ^= low
            rows.append(row)
        return rows

    def transpose(rows):
        out = [0] * l
        for r in range(l):
            q = rows[r]
            while q:
                low = q & -q
                c = low.bit_length() - 1
                out[c] |= 1 << r
                q ^= low
        return out

    Ar, Br = circ(a), circ(b)
    At, Bt = transpose(Ar), transpose(Br)
    HX = [(Ar[r] << l) | Br[r] for r in range(l)]
    HZ = [(Bt[r] << l) | At[r] for r in range(l)]
    return HX, HZ


def shift(p: int, s: int, l: int) -> int:
    out = 0
    q = p
    while q:
        low = q & -q
        e = low.bit_length() - 1
        out |= 1 << ((e + s) % l)
        q ^= low
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--ls", default="27,33,39,45,51,55,57,63")
    ap.add_argument("--max-tests", type=int, default=120)
    ap.add_argument("--json", default="gb_search.json")
    args = ap.parse_args()

    rng = random.Random(20261130)
    report = {"problem_id": "PHYS-0001", "kind": "generalized bicycle, weight 6",
              "results": {}}
    for l in [int(s) for s in args.ls.split(",")]:
        n = 2 * l
        min_k = -(-0.15 * n // 1)          # ceil(0.15 n)
        factors = factor_list(l)
        assert all(m == 1 for _, _, m in factors), f"l={l} not squarefree"
        polys = []
        for p, q in itertools.combinations(range(1, l), 2):
            polys.append((1 << 0) | (1 << p) | (1 << q))
        by_mask = {}
        for p in polys:
            by_mask.setdefault(mask_of(p, factors), []).append(p)
        masks = sorted(by_mask)
        print(f"=== n={n} (l={l}): {len(polys)} trinomials, {len(masks)} divisor classes, "
              f"min_k={min_k}", flush=True)

        # enumerate mask pairs, compute k, keep those that meet the rate floor
        pairs = []
        for i, ma in enumerate(masks):
            for mb in masks:
                shared = ma & mb
                gdeg = sum(factors[j][1] for j in range(len(factors)) if (shared >> j) & 1)
                k = 2 * gdeg
                if k >= min_k:
                    pairs.append((k, ma, mb))
        pairs.sort(reverse=True)
        print(f"    {len(pairs)} mask pairs meet k >= {min_k}; "
              f"best k = {pairs[0][0] if pairs else 0}", flush=True)

        best = None
        tested = 0
        seen_k = set()
        for k, ma, mb in pairs:
            if tested >= args.max_tests:
                break
            a = by_mask[ma][0]
            for _ in range(6):
                b = shift(by_mask[mb][0], rng.randrange(l), l)
                HX, HZ = build_gb(l, a, b)
                d = bf.distance_upto(HX, HZ, n, 6)
                tested += 1
                if d is not None and (best is None or (d, k) > (best["d"], best["k"])):
                    best = {"k": k, "d": d, "l": l, "a": a, "b": b}
                    print(f"    new best: [[{n},{k},{d}]]", flush=True)
                if tested >= args.max_tests:
                    break
            seen_k.add(k)
        report["results"][str(n)] = {"l": l, "min_k": min_k,
                                      "classes": len(masks), "tested": tested,
                                      "best": best}
        print(f"    done: tested {tested}, best {best}", flush=True)
        with open(args.json, "w", encoding="utf-8") as fh:
            json.dump(report, fh, indent=1)
    print(f"wrote {args.json}")


if __name__ == "__main__":
    main()
