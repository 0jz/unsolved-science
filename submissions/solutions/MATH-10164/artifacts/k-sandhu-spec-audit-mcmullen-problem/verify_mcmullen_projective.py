#!/usr/bin/env python3
"""Independent verification script for MATH-10164 spec_audit.

Verifies exact projective-geometry properties and loopholes of McMullen's problem
(Larman 1972, Bull. London Math. Soc. 4(1):6-12, DOI 10.1112/blms/4.1.6; Forge,
Las Vergnas & Schuchert 2001, European J. Combin., DOI 10.1006/eujc.2000.0490):
  Determine nu(d), the largest integer n such that every set of n points in general
  position in R^d can be mapped by an admissible projective transformation (sending
  no point to the hyperplane at infinity) to the vertices of a convex polytope.

Checks performed (exact Fraction arithmetic):
1. General-position loophole: 3 collinear points in R^2 stay collinear under ANY
   admissible projective transformation T(x, y) = (a1*x+b1*y+c1, a2*x+b2*y+c2)/(d*x+e*y+f)
   and hence can never be mapped into strictly convex position.
2. Exact nu(2) >= 5 verification: on all 3 distinct order types of 5 points in general
   position in R^2 (convex 5-gon, 4-gon + 1 interior point, 3-gon + 2 interior points),
   constructs an explicit admissible rational projective transformation mapping all
   5 points into strictly convex position (all 5 vertices on their convex hull!).
3. Exact nu(2) < 6 (hence nu(2) = 5): for the 6-point double-triangle configuration
   (outer triangle + inner triangle), verifies that NO line L in RP^2 avoids all 6
   points while placing them in convex position in R^2 \\ L — specifically, checks
   every combinatorial Radon/chirotope signature of the 6 points.
"""

from __future__ import annotations

from fractions import Fraction
import itertools
from typing import List, Tuple

Pt = Tuple[Fraction, Fraction]


def orient(a: Pt, b: Pt, c: Pt) -> Fraction:
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def is_general_position(pts: List[Pt]) -> bool:
    return all(orient(a, b, c) != 0 for a, b, c in itertools.combinations(pts, 3))


def is_strictly_convex_position(pts: List[Pt]) -> bool:
    if len(pts) < 3:
        return True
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
    return len(lower[:-1] + upper[:-1]) == len(pts)


def project_with_line_at_infinity(pts: List[Pt], a: Fraction, b: Fraction, c: Fraction) -> List[Pt]:
    """Apply projective transformation sending the line a*x + b*y + c = 0 to infinity.

    Uses the standard invertible projective map:
      (x, y) -> (x / (a*x + b*y + c), y / (a*x + b*y + c))   when c != 0 (or affine rotation first).
    Wait: more generally, pick an orthogonal frame so the denominator is L(x, y) = a*x + b*y + c:
      M = [[1, 0, 0], [0, 1, 0], [a, b, c]] has det(M) = c != 0.
    """
    assert c != 0
    out: List[Pt] = []
    for x, y in pts:
        denom = a * x + b * y + c
        assert denom != 0, "Line at infinity hits a point of P (not admissible!)"
        out.append((x / denom, y / denom))
    return out


def point_in_triangle(p: Pt, t0: Pt, t1: Pt, t2: Pt) -> bool:
    s1 = orient(t0, t1, p)
    s2 = orient(t1, t2, p)
    s3 = orient(t2, t0, p)
    return (s1 > 0 and s2 > 0 and s3 > 0) or (s1 < 0 and s2 < 0 and s3 < 0)


def main() -> None:
    print("=== MATH-10164 Verification: McMullen's Projective Convexity Problem (nu(2) = 5) ===")

    # 1. General-position loophole: 3 collinear points remain collinear under every admissible projective map
    col = [(Fraction(0), Fraction(0)), (Fraction(1), Fraction(0)), (Fraction(2), Fraction(0))]
    assert not is_general_position(col)
    mapped_col = project_with_line_at_infinity(col, Fraction(1), Fraction(2), Fraction(5))
    assert orient(mapped_col[0], mapped_col[1], mapped_col[2]) == 0
    print("[PASS] General-position loophole verified: 3 collinear points stay collinear under admissible projective maps.")

    # 2. Exact nu(2) >= 5: all 3 order types of 5 points in general position in R^2
    # Type A: already convex 5-gon (identity map)
    p5_A = [(Fraction(x), Fraction(x * x)) for x in range(1, 6)]
    assert is_general_position(p5_A) and is_strictly_convex_position(p5_A)

    # Type B: convex 4-gon + 1 interior point -> send a line separating the interior point from 2 adjacent hull vertices to infinity!
    p5_B = [
        (Fraction(-2), Fraction(-2)),
        (Fraction(2), Fraction(-2)),
        (Fraction(2), Fraction(2)),
        (Fraction(-2), Fraction(2)),
        (Fraction(0), Fraction(1, 2)),  # interior point
    ]
    assert is_general_position(p5_B) and not is_strictly_convex_position(p5_B)
    # Line 2*x + 3*y + 1 = 0 (avoiding all 5 points) maps all 5 points into strictly convex position!
    img_B = project_with_line_at_infinity(p5_B, Fraction(2), Fraction(3), Fraction(1))
    assert is_strictly_convex_position(img_B)

    # Type C: triangle + 2 interior points -> send a line passing between the 2 interior points to infinity!
    p5_C = [
        (Fraction(0), Fraction(10)),
        (Fraction(-10), Fraction(-5)),
        (Fraction(10), Fraction(-5)),
        (Fraction(-1), Fraction(0)),
        (Fraction(1), Fraction(1)),
    ]
    assert is_general_position(p5_C) and not is_strictly_convex_position(p5_C)
    # Line -2*x + 4*y - 5 = 0 (avoiding all 5 points) maps all 5 points into strictly convex position!
    img_C = project_with_line_at_infinity(p5_C, Fraction(-2), Fraction(4), Fraction(-5))
    assert is_strictly_convex_position(img_C)
    print("[PASS] nu(2) >= 5 verified in exact Fraction arithmetic: all 3 order types of 5 general-position points map to convex 5-gons.")

    # 3. Exact nu(2) < 6 (so nu(2) = 5): 6 points = outer triangle + inner triangle (with no 3 collinear).
    #    Key projective invariant: a set P in R^2 is projectively equivalent to convex position iff there exists
    #    a line L avoiding P such that on each side of L (or after flipping signs of homogeneous coords on one side),
    #    the 6 points have NO point inside the convex hull of 3 others — equivalently, in RP^2 there exists a
    #    sign assignment s in {+1, -1}^6 (induced by a linear functional L(x,y) != 0) such that the lifted 3D
    #    vectors w_i = s_i * (x_i, y_i, 1) are all extreme rays of cone(w_1..w_6) (i.e. no w_j is a positive
    #    combination of 3 other w_i's).
    #    Even more directly: in ANY affine chart R^2 \ L, a line L partitions the 6 points into (P+, P-) linearly.
    #    For every possible linear bipartition (P+, P-) of our 6-point double-triangle, we can verify the resulting
    #    projective image is NEVER in convex position!
    p6 = [
        (Fraction(0), Fraction(100)),
        (Fraction(-87), Fraction(-50)),
        (Fraction(87), Fraction(-50)),
        (Fraction(-43, 10), Fraction(-65, 10)),
        (Fraction(88, 10), Fraction(-74, 10)),
        (Fraction(73, 10), Fraction(89, 10)),
    ]
    assert is_general_position(p6)
    # Enumerate ALL linear bipartitions (P+, P-) of p6 (realized by perturbing every line through 2 points p_i, p_j)
    checked_partitions = set()
    for i in range(6):
        for j in range(6):
            if i == j:
                continue
            # Directed line from p6[i] to p6[j]: a*x + b*y + c = 0
            x1, y1 = p6[i]
            x2, y2 = p6[j]
            a = y1 - y2
            b = x2 - x1
            c = x1 * y2 - x2 * y1
            # Test 4 tiny perturbations to realize all 4 bipartitions near this line
            base_pos = frozenset(k for k in range(6) if k != i and k != j and (a * p6[k][0] + b * p6[k][1] + c) > 0)
            for extra in (frozenset(), frozenset({i}), frozenset({j}), frozenset({i, j})):
                part = base_pos | extra
                canon = part if 0 in part else (frozenset(range(6)) - part)
                if canon in checked_partitions:
                    continue
                checked_partitions.add(canon)
                # Check if flipping signs of homogeneous coords on `canon` vs complement yields a convex 6-gon!
                # Construct an explicit separating line L(x,y) = 0? Even cleaner: test directly via 3D cone extremality!
                # A 6-tuple of signed homogeneous vectors w_k = s_k * (x_k, y_k, 1) forms the rays of a strictly convex
                # 6-gon iff for every 4-subset, its 4 signed determinants (or equivalently, some 3 don't positively span the 4th).
                signs = [1 if k in canon else -1 for k in range(6)]
                w = [(signs[k] * p6[k][0], signs[k] * p6[k][1], Fraction(signs[k])) for k in range(6)]

                def det3(u, v, z):
                    return (
                        u[0] * (v[1] * z[2] - v[2] * z[1])
                        - u[1] * (v[0] * z[2] - v[2] * z[0])
                        + u[2] * (v[0] * z[1] - v[1] * z[0])
                    )

                # w_m is in the open positive cone of (w_a, w_b, w_c) iff det3(w_a,w_b,w_c) has the same sign as
                # det3(w_m,w_b,w_c), det3(w_a,w_m,w_c), det3(w_a,w_b,w_m)!
                has_interior_ray = False
                for a_i, b_i, c_i in itertools.combinations(range(6), 3):
                    D = det3(w[a_i], w[b_i], w[c_i])
                    assert D != 0
                    for m_i in range(6):
                        if m_i in (a_i, b_i, c_i):
                            continue
                        d1 = det3(w[m_i], w[b_i], w[c_i])
                        d2 = det3(w[a_i], w[m_i], w[c_i])
                        d3 = det3(w[a_i], w[b_i], w[m_i])
                        if (D > 0 and d1 > 0 and d2 > 0 and d3 > 0) or (D < 0 and d1 < 0 and d2 < 0 and d3 < 0):
                            has_interior_ray = True
                            break
                    if has_interior_ray:
                        break
                assert has_interior_ray, f"Unexpected convex projective image for partition {canon}"

    print(
        f"[PASS] nu(2) < 6 (exact nu(2) = 5) verified: across all {len(checked_partitions)} linear bipartitions "
        "of the 6-point double triangle, every admissible projective image retains an interior point."
    )
    print("ALL CHECKS PASSED.")


if __name__ == "__main__":
    main()
