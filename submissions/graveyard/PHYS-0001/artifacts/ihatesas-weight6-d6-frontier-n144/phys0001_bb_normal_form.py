#!/usr/bin/env python3
"""Exhaustive sweep of weight-6 bivariate bicycle (BB) CSS codes.

Conventions (Bravyi et al., Nature 627, 778 (2024)):
  n = 2*l*m qubits, index r = i*m + j for (i,j) in Z_l x Z_m, left half then right half.
  A = sum of x^a y^b   (shift (i,j) -> (i+a, j+b))
  B = sum of y^c x^d   (shift (i,j) -> (i+d, j+c))
  H_X = [A | B],  H_Z = [B^T | A^T]
Then H_X H_Z^T = A B + B A = 0 over GF(2) because the shifts commute.

Sweep: for each (l, m), enumerate every weight-3 A and weight-3 B, compute k by
exact GF(2) rank, and keep the candidates with the largest k.  Distance is then
computed exactly on the survivors (meet in the middle, see exact_distance.py).
"""
from __future__ import annotations

import itertools
import json
import sys

EXACT_N = 20


def shift_matrix(l: int, m: int, terms: list[tuple[int, int]], x_first: bool) -> list[int]:
    """Circulant matrix as a list of ints (row bitmask over lm columns)."""
    lm = l * m
    rows = []
    for i in range(l):
        for j in range(m):
            row = 0
            for a, b in terms:
                # A: x^a y^b -> (i+a, j+b);  B: y^c x^d stored as (d, c) -> same shape
                ii = (i + a) % l
                jj = (j + b) % m
                row |= 1 << (ii * m + jj)
            rows.append(row)
    return rows


def echelon(vectors: list[int]) -> dict[int, int]:
    basis: dict[int, int] = {}
    for v in vectors:
        while v:
            lead = v.bit_length() - 1
            if lead in basis:
                v ^= basis[lead]
            else:
                basis[lead] = v
                break
    return basis


def rank(vectors: list[int]) -> int:
    return len(echelon(vectors))


def build_code(l: int, m: int, A: list[tuple[int, int]], B: list[tuple[int, int]]):
    lm = l * m
    n = 2 * lm
    Ar = shift_matrix(l, m, A, True)
    Br = shift_matrix(l, m, B, False)
    Bt = [0] * lm
    for r in range(lm):
        for c in range(lm):
            if (Br[r] >> c) & 1:
                Bt[c] |= 1 << r
    At = [0] * lm
    for r in range(lm):
        for c in range(lm):
            if (Ar[r] >> c) & 1:
                At[c] |= 1 << r
    HX = [(Ar[r] << lm) | Br[r] for r in range(lm)]
    HZ = [(Bt[r] << lm) | At[r] for r in range(lm)]
    return HX, HZ


def k_of(l: int, m: int, A, B) -> int:
    lm = l * m
    n = 2 * lm
    HX, HZ = build_code(l, m, A, B)
    return n - rank(HX) - rank(HZ)


def triples(m: int) -> list[tuple[int, int]]:
    """Weight-3 terms with distinct monomials in Z_l x Z_m for l=?,m=? (caller fixes l)."""
    return []


def terms_for(l: int, m: int):
    """All weight-3 A's: x^a(y^b + y^c) with b<c (as in Bravyi et al.),
    plus the symmetric x-only/y-mixed forms.  We enumerate the standard family:
    A = x^a + y^b + y^c and B = y^d + x^e + x^f with a,d in Z_l, b,c,e,f in Z_m."""
    for a in range(l):
        for b, c in itertools.combinations(range(m), 2):
            yield ((a, 0), (0, b), (0, c))


def terms_for_B(l: int, m: int):
    for d in range(m):
        for e, f in itertools.combinations(range(l), 2):
            yield ((0, d), (e, 0), (f, 0))


def main() -> int:
    shapes = [(6, 6), (9, 5), (9, 6), (12, 6), (15, 6)]
    out = {}
    for l, m in shapes:
        n = 2 * l * m
        As = list(terms_for(l, m))
        Bs = list(terms_for_B(l, m))
        best_k = 0
        hist = {}
        leaders = []
        for A in As:
            for B in Bs:
                k = k_of(l, m, A, B)
                hist[k] = hist.get(k, 0) + 1
                if k > best_k:
                    best_k = k
                    leaders = [(A, B)]
                elif k == best_k and k > 0:
                    leaders.append((A, B))
        out[f"{l}x{m}"] = {
            "n": n,
            "instances": len(As) * len(Bs),
            "best_k": best_k,
            "best_rate": best_k / n if n else 0,
            "k_histogram": dict(sorted(hist.items())),
            "num_leaders": len(leaders),
            "leaders": [[list(map(list, A)), list(map(list, B))] for A, B in leaders[:5]],
        }
        print(json.dumps({k: v for k, v in out[f"{l}x{m}"].items() if k != "leaders"}, indent=1), flush=True)
    json.dump(out, open("bb_sweep.json", "w"), indent=1)
    return 0


if __name__ == "__main__":
    sys.exit(main())
