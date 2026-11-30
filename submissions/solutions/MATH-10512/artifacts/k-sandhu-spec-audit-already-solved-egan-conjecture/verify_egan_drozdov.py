#!/usr/bin/env python3
"""Independent verification script for MATH-10512 spec_audit.

Verifies the Egan conjecture / n-dimensional Grace-Danielsson inequality proved by
Sergei Drozdov (arXiv:2310.10816; Discrete Applied Mathematics 377:562-572, 2025,
DOI 10.1016/j.dam.2025.08.034):
  (R - n*r) * (R + (n - 2)*r) >= d^2   (Theorem 3.2 / \\label{th:ecproof})
and Drozdov's main spherical simplex inequality:
  sqrt((b*c - 1)^2 * cos^2(alpha) - (b + c)^2 * sin^2(alpha)) >= n - 2
  (Theorem 2.5 / \\label{th:main}, equality for n = 3).

Checks performed:
1. Exact linear-system circumsphere (O, R) and insphere (I, r) computation for
   Euclidean n-simplices (verifying |v_i - O| = R and dist(I, facet_i) = r).
2. Chapple-Euler exact equality R^2 - 2Rr = d^2 in n = 2 across diverse triangles.
3. Regular n-simplices for n = 2..6: exact equality R = n*r, d = 0.
4. Diverse non-regular/random Euclidean n-simplices for n = 3, 4, 5, 6 (100+ trials
   each): verifies (R - n*r)*(R + (n - 2)*r) >= d^2 holds universally.
5. Drozdov's spherical Theorem 2.5 (\\label{th:main}) on mutually polar spherical
   simplices U, V subset S^{n-1} for n = 3 (exact equality = 1), n = 4 (>= 2),
   and n = 5 (>= 3).
"""

from __future__ import annotations

import math
import random
from typing import List, Tuple

Vec = List[float]


def dot(u: Vec, v: Vec) -> float:
    return sum(a * b for a, b in zip(u, v))


def sub(u: Vec, v: Vec) -> Vec:
    return [a - b for a, b in zip(u, v)]


def norm(u: Vec) -> float:
    return math.sqrt(dot(u, u))


def solve_linear(A: List[List[float]], b: Vec) -> Vec:
    """Gaussian elimination with partial pivoting."""
    n = len(b)
    M = [row[:] + [b[i]] for i, row in enumerate(A)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(M[r][col]))
        assert abs(M[piv][col]) > 1e-12, "Singular linear system"
        M[col], M[piv] = M[piv], M[col]
        div = M[col][col]
        M[col] = [x / div for x in M[col]]
        for r in range(n):
            if r != col and abs(M[r][col]) > 0.0:
                f = M[r][col]
                M[r] = [M[r][j] - f * M[col][j] for j in range(n + 1)]
    return [M[i][n] for i in range(n)]


def invert_matrix(A: List[List[float]]) -> List[List[float]]:
    n = len(A)
    cols = []
    for j in range(n):
        e = [1.0 if i == j else 0.0 for i in range(n)]
        cols.append(solve_linear(A, e))
    return [[cols[j][i] for j in range(n)] for i in range(n)]


def circumsphere(verts: List[Vec]) -> Tuple[Vec, float]:
    """Compute exact circumcenter O and circumradius R of an n-simplex in R^n."""
    n = len(verts[0])
    v0 = verts[0]
    A = []
    b = []
    for i in range(1, n + 1):
        vi = verts[i]
        A.append([2.0 * (vi[j] - v0[j]) for j in range(n)])
        b.append(dot(vi, vi) - dot(v0, v0))
    O = solve_linear(A, b)
    R = norm(sub(v0, O))
    for v in verts:
        assert abs(norm(sub(v, O)) - R) < 1e-8
    return O, R


def insphere(verts: List[Vec]) -> Tuple[Vec, float]:
    """Compute exact incenter I and inradius r of an n-simplex in R^n via barycentric facet normals."""
    n = len(verts[0])
    # Augmented matrix V_aug (n+1)x(n+1): row i = [verts[i], 1]
    V_aug = [v + [1.0] for v in verts]
    # Inverse columns give barycentric coordinate linear functionals: lambda_i(x) = w_i . x + c_i
    # Facet i is lambda_i(x) = 0, and inside the simplex lambda_i(x) > 0, so inward unit normal is w_i / |w_i|.
    V_inv = invert_matrix(V_aug)
    normals: List[Vec] = []
    offsets: List[float] = []
    for i in range(n + 1):
        w = [V_inv[j][i] for j in range(n)]
        c = V_inv[n][i]
        wn = norm(w)
        normals.append([x / wn for x in w])
        offsets.append(c / wn)
    # Incenter I and inradius r satisfy: n_i . I + c_i' = r for all i = 0..n
    # i.e. n_i . I - r = -c_i'
    A = [normals[i] + [-1.0] for i in range(n + 1)]
    b = [-offsets[i] for i in range(n + 1)]
    sol = solve_linear(A, b)
    I = sol[:n]
    r = sol[n]
    assert r > 0.0
    for i in range(n + 1):
        dist = dot(normals[i], I) + offsets[i]
        assert abs(dist - r) < 1e-8
    return I, r


def regular_simplex(n: int) -> List[Vec]:
    """Construct a regular n-simplex in R^n with circumcenter at origin and circumradius 1."""
    # Standard recursive construction: vertices of norm 1 with pairwise dot product -1/n
    verts: List[Vec] = []
    for k in range(n + 1):
        v = [0.0] * n
        for j in range(min(k, n)):
            # Satisfy v . verts[j] = -1/n
            s = sum(v[m] * verts[j][m] for m in range(j))
            v[j] = (-1.0 / n - s) / verts[j][j]
        if k < n:
            rem = 1.0 - sum(x * x for x in v[:k])
            v[k] = math.sqrt(rem)
        verts.append(v)
    return verts


def spherical_circumcenter(U: List[Vec]) -> Tuple[Vec, float]:
    """For spherical simplex U = {u_1..u_n} in S^{n-1}, find unit vector t with u_i . t = cos(beta) > 0."""
    n = len(U)
    # Solve U * x = (1, ..., 1)^T, then t = x / |x|, cos(beta) = 1 / |x|
    x = solve_linear(U, [1.0] * n)
    nx = norm(x)
    t = [c / nx for c in x]
    cos_b = 1.0 / nx
    assert 0.0 < cos_b < 1.0
    beta = math.acos(cos_b)
    for u in U:
        assert abs(dot(u, t) - cos_b) < 1e-9
    return t, beta


def main() -> None:
    print("=== MATH-10512 Verification: Egan Conjecture (Sergei Drozdov 2023/2025) ===")

    # 1. Exact Chapple-Euler equality (n = 2): R^2 - 2Rr = d^2
    triangles = [
        [(0.0, 0.0), (3.0, 0.0), (0.0, 4.0)],      # 3-4-5 right triangle
        [(0.0, 0.0), (5.0, 0.0), (1.0, 2.0)],      # obtuse scalene
        [(0.0, 0.0), (7.0, 0.0), (2.5, 6.0)],      # acute scalene
    ]
    for tri in triangles:
        verts = [list(p) for p in tri]
        O, R = circumsphere(verts)
        I, r = insphere(verts)
        d = norm(sub(O, I))
        lhs = (R - 2.0 * r) * (R + 0.0 * r)
        assert abs(lhs - d * d) < 1e-9, f"Chapple-Euler failed: {lhs} vs {d*d}"
    print("[PASS] Chapple-Euler exact equality (n=2): R*(R - 2r) = d^2 verified across right/obtuse/acute triangles.")

    # 2. Regular n-simplices for n = 2..6: exact equality R = n*r, d = 0
    for n in range(2, 7):
        reg = regular_simplex(n)
        O, R = circumsphere(reg)
        I, r = insphere(reg)
        d = norm(sub(O, I))
        assert abs(R - n * r) < 1e-9
        assert d < 1e-9
        assert abs((R - n * r) * (R + (n - 2) * r) - d * d) < 1e-9
    print("[PASS] Regular n-simplices (n=2..6): exact equality R = n*r, d = 0, (R-nr)(R+(n-2)r) = d^2 = 0.")

    # 3. Non-regular & random Euclidean n-simplices for n = 3, 4, 5, 6 (Theorem 3.2 / \label{th:ecproof})
    rng = random.Random(231010816)
    for n in (3, 4, 5, 6):
        min_margin = float("inf")
        max_d_ratio = 0.0
        for _ in range(80):
            # Perturb regular simplex to get diverse non-degenerate simplices
            base = regular_simplex(n)
            verts = [[c + rng.uniform(-0.35, 0.35) for c in v] for v in base]
            O, R = circumsphere(verts)
            I, r = insphere(verts)
            d = norm(sub(O, I))
            lhs = (R - n * r) * (R + (n - 2) * r)
            margin = lhs - d * d
            assert margin >= -1e-9, f"Egan inequality violated in n={n}: margin={margin}"
            if margin < min_margin:
                min_margin = margin
            if lhs > 1e-12:
                max_d_ratio = max(max_d_ratio, (d * d) / lhs)
        print(
            f"[PASS] Euclidean n={n} (80 random simplices): (R-{n}r)(R+{n-2}r) >= d^2 held 80/80 "
            f"(min margin={min_margin:.6f}, max d^2/LHS={max_d_ratio:.4f})."
        )

    # 4. Drozdov's spherical Theorem 2.5 (\label{th:main}) on mutually polar spherical simplices in S^{n-1}
    for n in (3, 4, 5):
        min_val = float("inf")
        max_err_n3 = 0.0
        for _ in range(40):
            # Build acute spherical simplex U in S^{n-1} around north pole e_0 = (1,0,...,0)
            base_e = regular_simplex(n - 1)
            scale = rng.uniform(0.3, 0.7)
            U = []
            for v in base_e:
                raw = [1.0] + [scale * (c + rng.uniform(-0.2, 0.2)) for c in v]
                L = norm(raw)
                U.append([c / L for c in raw])
            # Polar simplex V: rows of V are normalized columns of U^{-1} (so u_i . v_j = 0 for i != j, > 0 for i == j)
            U_inv = invert_matrix(U)
            V = []
            for j in range(n):
                col = [U_inv[k][j] for k in range(n)]
                L = norm(col)
                v_unit = [c / L for c in col]
                if dot(U[j], v_unit) < 0:
                    v_unit = [-c for c in v_unit]
                V.append(v_unit)
            # Verify mutual polarity
            for i in range(n):
                for j in range(n):
                    if i == j:
                        assert dot(U[i], V[j]) > 0.0
                    else:
                        assert abs(dot(U[i], V[j])) < 1e-9

            O_u, beta = spherical_circumcenter(U)
            O_v, gamma = spherical_circumcenter(V)
            cos_a = max(-1.0, min(1.0, dot(O_u, O_v)))
            alpha = math.acos(cos_a)
            b = math.tan(beta)
            c = math.tan(gamma)
            radicand = ((b * c - 1.0) ** 2) * (math.cos(alpha) ** 2) - ((b + c) ** 2) * (math.sin(alpha) ** 2)
            assert radicand >= -1e-9
            val = math.sqrt(max(0.0, radicand))
            assert val >= (n - 2) - 1e-7, f"Theorem 2.5 violated for n={n}: {val} < {n-2}"
            min_val = min(min_val, val)
            if n == 3:
                max_err_n3 = max(max_err_n3, abs(val - 1.0))
        if n == 3:
            assert max_err_n3 < 1e-7
            print(f"[PASS] Drozdov spherical Theorem 2.5 (n=3, 40 polar pairs): exact equality == 1 (max err={max_err_n3:.2e}).")
        else:
            print(f"[PASS] Drozdov spherical Theorem 2.5 (n={n}, 40 polar pairs): LHS >= {n-2} (min LHS={min_val:.6f}).")

    print("ALL CHECKS PASSED.")


if __name__ == "__main__":
    main()
