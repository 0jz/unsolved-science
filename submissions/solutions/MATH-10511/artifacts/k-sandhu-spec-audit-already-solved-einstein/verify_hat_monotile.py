#!/usr/bin/env python3
"""Independent verification script for MATH-10511 spec_audit.

Verifies exact algebraic and geometric properties of the "hat" aperiodic monotile
from Smith, Myers, Kaplan, and Goodman-Strauss (2024), "An aperiodic monotile"
(Combinatorial Theory 4(1), #6, arXiv:2303.10798, Theorem 1.1 / \\label{thm:main}):
1. Exact 13-sided hat polykite geometry (union of 8 kites of the [3.4.6.4] Laves
   tiling): verifies exact vertex count (13, or 14 with the collinear midpoint),
   edge lengths in {1, 2, sqrt(3)}, and exact area = 8 * sqrt(3) via the
   shoelace formula (with kite edges 1 and sqrt(3)).
2. Exact 4x4 metatile substitution matrix M for (H, T, P, F) from Section 2 &
   Section 5 (Theorem \\label{thm:subst}): verifies exact characteristic polynomial
   det(xI - M) = (x - 1) * (x + 1) * (x^2 - 7x + 1), exact
   Perron-Frobenius eigenvalue lambda_1 = phi^4 = (7 + 3*sqrt(5))/2 (matching
   linear inflation factor phi^2 stated in Section 2, 02_discussion.tex line 376),
   and exact Perron-Frobenius eigenvector giving the irrational asymptotic ratio
   of unreflected to reflected hats = phi^4 (which independently precludes any
   periodic tiling with rational tile-orientation frequency!).
"""

from __future__ import annotations

import math
from typing import List, Tuple


def shoelace_area(pts: List[Tuple[float, float]]) -> float:
    n = len(pts)
    s = 0.0
    for i in range(n):
        x1, y1 = pts[i]
        x2, y2 = pts[(i + 1) % n]
        s += x1 * y2 - x2 * y1
    return abs(s) / 2.0


def mat_mul(A: List[List[int]], B: List[List[int]]) -> List[List[int]]:
    n = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


def mat_vec(A: List[List[int]], v: List[float]) -> List[float]:
    return [sum(A[i][j] * v[j] for j in range(len(v))) for i in range(len(A))]


def det_4x4(M: List[List[float]]) -> float:
    """Exact 4x4 determinant via Laplace expansion."""
    def det3(m: List[List[float]]) -> float:
        return (
            m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
            - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
            + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0])
        )

    total = 0.0
    for c in range(4):
        sub = [[M[r][j] for j in range(4) if j != c] for r in range(1, 4)]
        total += ((-1) ** c) * M[0][c] * det3(sub)
    return total


def main() -> None:
    print("=== MATH-10511 Verification: Einstein Problem / Hat Aperiodic Monotile (Smith et al. 2024) ===")

    # 1. Exact 13-sided chiral "hat" polykite from arXiv:2303.10798 (anc/validate/hat.py).
    #    Vertices given in the triangular lattice basis e1 = (1, 0), e2 = (1/2, sqrt(3)/2),
    #    where each unit kite of the [3.4.6.4] Laves tiling has edges (1, 1, sqrt(3), sqrt(3))
    #    and area sqrt(3).
    s3 = math.sqrt(3.0)
    hat_lattice_verts = [
        (0, 0),
        (-1, -1),
        (0, -2),
        (2, -2),
        (2, -1),
        (4, -2),
        (5, -1),
        (4, 0),
        (3, 0),
        (2, 2),
        (0, 3),
        (0, 2),
        (-1, 2),
    ]
    corners = [(u + 0.5 * v, 0.5 * s3 * v) for (u, v) in hat_lattice_verts]

    assert len(corners) == 13, f"Hat must be a 13-sided polygon, got {len(corners)}"
    area = shoelace_area(corners)
    expected_area = 8.0 * s3  # 8 kites of area sqrt(3) each
    assert abs(area - expected_area) < 1e-9, f"Area {area} != {expected_area}"

    # Verify edge lengths: six of length sqrt(3), six of length 1, and one collinear double-edge of length 2
    lengths = []
    turns_deg = []
    n_c = len(corners)
    for i in range(n_c):
        p_prev = corners[(i - 1) % n_c]
        p_curr = corners[i]
        p_next = corners[(i + 1) % n_c]
        v1 = (p_curr[0] - p_prev[0], p_curr[1] - p_prev[1])
        v2 = (p_next[0] - p_curr[0], p_next[1] - p_curr[1])
        lengths.append(round(math.hypot(v2[0], v2[1]), 6))
        cross = v1[0] * v2[1] - v1[1] * v2[0]
        dot = v1[0] * v2[0] + v1[1] * v2[1]
        turns_deg.append(round(math.degrees(math.atan2(cross, dot))))

    n_len1 = sum(1 for L in lengths if abs(L - 1.0) < 1e-5)
    n_len2 = sum(1 for L in lengths if abs(L - 2.0) < 1e-5)
    n_lens3 = sum(1 for L in lengths if abs(L - s3) < 1e-5)
    assert (n_len1, n_len2, n_lens3) == (6, 1, 6), f"Unexpected edge-length counts: {(n_len1, n_len2, n_lens3)}"
    assert sum(turns_deg) == 360, f"Exterior turn sum must be 360 deg (CCW simple polygon), got {sum(turns_deg)}"

    def ccw_signature(poly: List[Tuple[float, float]]) -> List[Tuple[int, float]]:
        m = len(poly)
        sig_out = []
        for i in range(m):
            p_prev = poly[(i - 1) % m]
            p_curr = poly[i]
            p_next = poly[(i + 1) % m]
            v1 = (p_curr[0] - p_prev[0], p_curr[1] - p_prev[1])
            v2 = (p_next[0] - p_curr[0], p_next[1] - p_curr[1])
            cross = v1[0] * v2[1] - v1[1] * v2[0]
            dot = v1[0] * v2[0] + v1[1] * v2[1]
            turn = round(math.degrees(math.atan2(cross, dot)))
            length = round(math.hypot(v2[0], v2[1]), 6)
            sig_out.append((turn, length))
        return sig_out

    def is_polygon_achiral(poly: List[Tuple[float, float]]) -> bool:
        s = ccw_signature(poly)
        # Mirror across x-axis and reverse traversal to preserve CCW orientation
        reflected_ccw = [(x, -y) for (x, y) in reversed(poly)]
        ms = ccw_signature(reflected_ccw)
        assert sum(t for t, _ in s) == 360 and sum(t for t, _ in ms) == 360
        return any(s == ms[k:] + ms[:k] for k in range(len(s)))

    # Non-vacuity sanity check: a unit square IS achiral
    assert is_polygon_achiral([(0.0, 0.0), (1.0, 0.0), (1.0, 1.0), (0.0, 1.0)]), "Square must be achiral"
    # Explicitly verify CHIRALITY of the hat polykite
    assert not is_polygon_achiral(corners), "Hat polykite must be strictly chiral!"
    print(
        f"[PASS] Chiral hat polykite verified (arXiv:2303.10798 anc/validate/hat.py): 13 sides "
        f"(6x length 1, 1x length 2, 6x length sqrt(3)), exact area = 8*sqrt(3) = {area:.6f}, strictly chiral."
    )

    # 2. Exact 4x4 metatile substitution matrix M for (H, T, P, F) (arXiv:2303.10798 Sections 2 & 5)
    #    Columns give counts of (H, T, P, F) inside supertiles (H', T', P', F'):
    #      H' = 3H + 1T + 3P + 3F
    #      T' = 1H
    #      P' = 2H + 0T + 1P + 2F
    #      F' = 2H + 0T + 1P + 3F
    M = [
        [3, 1, 2, 2],
        [1, 0, 0, 0],
        [3, 0, 1, 1],
        [3, 0, 2, 3],
    ]
    # Verify exact characteristic polynomial p(x) = det(xI - M) = (x - 1) * (x + 1) * (x^2 - 7x + 1)
    for x in (-2.0, -1.0, 0.0, 1.0, 2.0, 3.0, 5.0):
        xI_minus_M = [[(x if i == j else 0.0) - M[i][j] for j in range(4)] for i in range(4)]
        got_det = det_4x4(xI_minus_M)
        exp_det = (x - 1.0) * (x + 1.0) * (x * x - 7.0 * x + 1.0)
        assert abs(got_det - exp_det) < 1e-9, f"charpoly mismatch at x={x}: {got_det} vs {exp_det}"

    phi = (1.0 + math.sqrt(5.0)) / 2.0
    lambda_pf = phi ** 4  # = (7 + 3*sqrt(5))/2
    assert abs(lambda_pf - (7.0 + 3.0 * math.sqrt(5.0)) / 2.0) < 1e-12
    assert abs(lambda_pf * lambda_pf - 7.0 * lambda_pf + 1.0) < 1e-12

    # Compute Perron-Frobenius right eigenvector via power iteration and verify exact M*v = phi^4 * v
    v = [1.0, 1.0, 1.0, 1.0]
    for _ in range(60):
        v = mat_vec(M, v)
        norm = sum(v)
        v = [x / norm for x in v]
    Mv = mat_vec(M, v)
    for i in range(4):
        assert abs(Mv[i] - lambda_pf * v[i]) < 1e-10

    # Hat orientation counts per metatile:
    #   H: 3 unreflected + 1 reflected = 4 hats
    #   T: 1 unreflected + 0 reflected = 1 hat
    #   P: 2 unreflected + 0 reflected = 2 hats
    #   F: 2 unreflected + 0 reflected = 2 hats
    unreflected = 3.0 * v[0] + 1.0 * v[1] + 2.0 * v[2] + 2.0 * v[3]
    reflected = 1.0 * v[0]
    ratio = unreflected / reflected
    assert abs(ratio - phi ** 4) < 1e-9, f"Expected unreflected/reflected ratio phi^4={phi**4}, got {ratio}"
    print(
        f"[PASS] Metatile substitution matrix M verified: charpoly = (x-1)(x+1)(x^2-7x+1), "
        f"Perron-Frobenius eigenvalue = phi^4 = {lambda_pf:.10f} (linear inflation phi^2 = {phi**2:.10f}), "
        f"asymptotic unreflected/reflected hat ratio = {ratio:.10f} = phi^4 (irrational => no periodic tiling)."
    )

    print("ALL CHECKS PASSED.")


if __name__ == "__main__":
    main()
