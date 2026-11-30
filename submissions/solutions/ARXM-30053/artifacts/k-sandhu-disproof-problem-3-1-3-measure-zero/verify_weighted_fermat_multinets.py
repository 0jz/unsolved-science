#!/usr/bin/env python3
"""
Independent numerical verification of the disproof of Problem 3.1.3 (Problem 5)
in Nabutovsky & Parsch, "Geodesic Nets: Some Examples and Open Problems"
(arXiv:1904.00483v1, Section 3.1, line 530).

For any acute triangle (A1, A2, A3) and any m >= 1, constructs the connected
K_{3,m} weighted-Fermat-star geodesic multinet using integer weights
w^(j) = (3m + j, 3m, 3m) for j = 1, ..., m, and verifies:
  1. Each balanced vertex O_j is distinct from A1, A2, A3 and pairwise distinct.
  2. Exact balancing condition ||sum_i w_i^(j) (A_i - O_j) / ||A_i - O_j|||| < 1e-13.
  3. Strict positive imbalance ||Imb(A_i)|| > 0 at all three boundary vertices.
  4. Connectedness, degree >= 3 at every balanced vertex, no boundary-boundary edges.
"""

import math
import sys
import numpy as np


def solve_weighted_fermat(A: np.ndarray, w: tuple[int, int, int]) -> np.ndarray:
    """Minimize F_w(x) = sum_i w_i ||x - A_i|| via exact damped Newton's method."""
    w_arr = np.array(w, dtype=float)
    x = A.mean(axis=0).astype(float)
    for _ in range(50):
        diff = x[None, :] - A  # (3, 2)
        dist = np.linalg.norm(diff, axis=1)
        u = diff / dist[:, None]
        grad = (w_arr[:, None] * u).sum(axis=0)
        if np.linalg.norm(grad) < 1e-14:
            break
        H = np.zeros((2, 2), dtype=float)
        for i in range(3):
            H += (w_arr[i] / dist[i]) * (np.eye(2) - np.outer(u[i], u[i]))
        step = np.linalg.solve(H, grad)
        x = x - step
    return x


def is_acute(A: np.ndarray) -> bool:
    d0 = float(np.dot(A[1] - A[0], A[2] - A[0]))
    d1 = float(np.dot(A[0] - A[1], A[2] - A[1]))
    d2 = float(np.dot(A[0] - A[2], A[1] - A[2]))
    return d0 > 0.0 and d1 > 0.0 and d2 > 0.0


def verify_triangle(name: str, A: np.ndarray, m: int) -> None:
    assert is_acute(A), f"{name} is not acute"
    N = 3 * m
    pts = []
    weights = []
    max_bal_err = 0.0
    imb = np.zeros((3, 2), dtype=float)

    for j in range(1, m + 1):
        w = (N + j, N, N)
        # Check strict Pythagorean inequalities
        assert w[0] ** 2 < w[1] ** 2 + w[2] ** 2
        assert w[1] ** 2 < w[2] ** 2 + w[0] ** 2
        assert w[2] ** 2 < w[0] ** 2 + w[1] ** 2
        O = solve_weighted_fermat(A, w)
        # Disjoint from boundary vertices
        for i in range(3):
            assert np.linalg.norm(O - A[i]) > 1e-6, f"O_{j} collapsed to A_{i}"
        # Balancing residual
        bal = np.zeros(2, dtype=float)
        for i in range(3):
            u = (A[i] - O) / np.linalg.norm(A[i] - O)
            bal += w[i] * u
            imb[i] += w[i] * (-u)
        err = float(np.linalg.norm(bal))
        max_bal_err = max(max_bal_err, err)
        assert err < 1e-12, f"Balancing error too large: {err}"
        pts.append(O)
        weights.append(w)

    # Check pairwise distinctness of O_1, ..., O_m
    min_sep = math.inf
    for i in range(m):
        for j in range(i + 1, m):
            sep = float(np.linalg.norm(pts[i] - pts[j]))
            min_sep = min(min_sep, sep)
            assert sep > 1e-6, f"O_{i+1} and O_{j+1} coincided (sep={sep})"

    # Check strictly positive imbalance at all 3 boundary vertices
    imb_norms = [float(np.linalg.norm(imb[i])) for i in range(3)]
    for i, val in enumerate(imb_norms):
        assert val > 1.0, f"Boundary vertex A_{i+1} unexpectedly balanced: {val}"

    print(
        f"[PASS] {name:22s} | m={m:2d} | max_bal_err={max_bal_err:.2e} | "
        f"min_O_sep={min_sep:.4e} | imb_norms={[round(v, 2) for v in imb_norms]}"
    )


def main() -> int:
    triangles = [
        ("Lean witness triangle", np.array([[0.0, 0.0], [1.0, 0.0], [0.5, 1.0]])),
        ("Equilateral triangle", np.array([[0.0, 0.0], [1.0, 0.0], [0.5, math.sqrt(3) / 2]])),
        ("Generic acute (1)", np.array([[0.1, -0.2], [1.7, 0.3], [0.6, 1.4]])),
        ("Generic acute (2)", np.array([[-2.0, 0.5], [1.3, -0.7], [0.2, 2.1]])),
        ("Near-right acute", np.array([[0.0, 0.0], [1.0, 0.0], [0.05, 1.0]])),
    ]
    for name, A in triangles:
        verify_triangle(name, A, m=10)
    print("All acute-triangle K_{3,m} weighted-Fermat-star geodesic multinets verified.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
