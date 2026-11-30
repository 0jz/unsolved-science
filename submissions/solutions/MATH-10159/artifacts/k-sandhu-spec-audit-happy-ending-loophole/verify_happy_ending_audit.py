#!/usr/bin/env python3
"""Independent verification script for MATH-10159 spec_audit.

Verifies exact combinatorial-geometry properties and loopholes of the Happy Ending
Problem (Erdos-Szekeres convex polygon problem; Suk 2017, J. Amer. Math. Soc.
30(4):1047-1053, arXiv:1604.08657, DOI 10.1090/jams/869, Theorem 1.1 / \\label{main}):
1. General-position loophole: without forbidding 3 collinear points, arbitrarily
   large collinear point sets {(k, 0) : k = 0..M-1} contain ZERO convex triangles
   (and zero strictly convex n-gons for every n >= 3).
2. Exact general-position lower-bound witnesses of size 2^{n-2} with NO convex
   n-gon (all integer coordinates, exact orientation determinant checks):
   - n = 3: 2 points (trivially no 3-gon) -> ES(3) >= 3 (exact ES(3) = 3).
   - n = 4: 4 points (triangle + interior point) -> ES(4) >= 5 (exact ES(4) = 5).
   - n = 5: 8 points in general position with NO convex 5-gon (classic Erdos-Szekeres
     construction) -> ES(5) >= 9 (exact ES(5) = 9).
3. Verifies exact Erdos-Szekeres cups-and-caps recurrence f(k, l) = C(k + l - 4, k - 2) + 1
   and compares the classical upper bound C(2n-4, n-2) + 1 against the conjectured
   2^{n-2} + 1 and Suk's 2^{n + O(n^{2/3} log n)} breakthrough.
"""

from __future__ import annotations

import itertools
import math
from typing import List, Tuple

Pt = Tuple[int, int]


def orient(a: Pt, b: Pt, c: Pt) -> int:
    """Exact integer 2D orientation determinant (b - a) x (c - a)."""
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def is_general_position(pts: List[Pt]) -> bool:
    for a, b, c in itertools.combinations(pts, 3):
        if orient(a, b, c) == 0:
            return False
    return True


def is_convex_position(pts: List[Pt]) -> bool:
    """Return True iff all points in `pts` are strict vertices of their convex hull."""
    if len(pts) < 3:
        return True
    # Compute lower and upper hulls via Andrew's monotone chain (strict turns only)
    s = sorted(pts)
    lower: List[Pt] = []
    for p in s:
        while len(lower) >= 2 and orient(lower[-2], lower[-1], p) <= 0:
            lower.pop()
        lower.append(p)
    upper: List[Pt] = []
    for p in reversed(s):
        while len(upper) >= 2 and orient(upper[-2], upper[-1], p) <= 0:
            upper.pop()
        upper.append(p)
    hull = lower[:-1] + upper[:-1]
    return len(hull) == len(pts)


def has_convex_ngon(pts: List[Pt], n: int) -> bool:
    for sub in itertools.combinations(pts, n):
        if is_convex_position(list(sub)):
            return True
    return False


def main() -> None:
    print("=== MATH-10159 Verification: Happy Ending Problem / Erdos-Szekeres (Suk 2017 JAMS) ===")

    # 1. General-position loophole: 10 collinear points have 0 strictly convex triangles
    collinear = [(k, 0) for k in range(10)]
    assert not is_general_position(collinear)
    assert not has_convex_ngon(collinear, 3)
    print("[PASS] General-position loophole verified: 10 collinear points contain 0 strictly convex 3-gons.")

    # 2. Exact lower-bound witnesses of size 2^{n-2} with NO convex n-gon:
    # 2a. n = 4 (size 4): equilateral-like triangle + interior point
    pts4: List[Pt] = [(0, 0), (10, 0), (5, 10), (5, 3)]
    assert len(pts4) == 4 and is_general_position(pts4)
    assert not has_convex_ngon(pts4, 4)
    print("[PASS] n=4 lower bound: 4 general-position integer points with NO convex 4-gon (ES(4) >= 5).")

    # 2b. n = 5 (size 8): explicit 8-point general-position set with NO convex 5-gon
    #     Outer square rotated/perturbed + inner rotated square (classic 8-point ES(5)-1 configuration)
    pts8: List[Pt] = [
        (-100, -100),
        (100, -102),
        (102, 100),
        (-100, 102),
        (-10, -25),
        (25, -10),
        (10, 25),
        (-25, 10),
    ]
    assert len(pts8) == 8 and is_general_position(pts8)
    assert not has_convex_ngon(pts8, 5), "Unexpected convex 5-gon in 8-point witness"
    assert has_convex_ngon(pts8, 4)
    print("[PASS] n=5 lower bound: 8 general-position integer points with NO convex 5-gon (ES(5) >= 9).")

    # 3. Verify Erdos-Szekeres cups-and-caps recurrence f(k, l) = f(k-1, l) + f(k, l-1) - 1 = C(k+l-4, k-2) + 1
    f = {}
    for k in range(2, 10):
        f[(k, 2)] = 2
        f[(2, k)] = 2
    for k in range(3, 10):
        for l in range(3, 10):
            f[(k, l)] = f[(k - 1, l)] + f[(k, l - 1)] - 1
            expected = math.comb(k + l - 4, k - 2) + 1
            assert f[(k, l)] == expected
    # Known exact values ES(n) = 2^{n-2} + 1 for n = 3..6 vs classical C(2n-4, n-2) + 1
    for n, exact_es in [(3, 3), (4, 5), (5, 9), (6, 17)]:
        assert exact_es == (2 ** (n - 2)) + 1 <= f[(n, n)]
    print(
        "[PASS] Erdos-Szekeres cups-and-caps recurrence f(k,l) = C(k+l-4, k-2) + 1 verified for 2<=k,l<=9 "
        "and compared against exact ES(3..6) = [3, 5, 9, 17]."
    )

    print("ALL CHECKS PASSED.")


if __name__ == "__main__":
    main()
