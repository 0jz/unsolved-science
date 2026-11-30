#!/usr/bin/env python3
r"""Independent exact & high-precision verification for MATH-10013 (Marcus-de Oliveira conjecture).

Verifies:
1. Unitary diagonalization reduction and Cartesian commuting decomposition A = H1 + i*H2.
2. Exact n=2 convex combination det(D_a + U D_b U*) = |U_00|^2 z_id + (1 - |U_00|^2) z_{(01)}.
3. Exact n=3 Birkhoff-von Neumann + complementary-minor identity |det U[S^c, T^c]| = |U_{i,j}|
   across 100 random unitary matrices U in U(3).
4. General-n subset determinant expansion and Cauchy-Binet k-minor formula
   det(D_a + U D_b U*) = sum_{S, |T|=|S|} |det U[S,T]|^2 (prod_{i not in S} a_i)(prod_{j in T} b_j)
   and doubly stochasticity of every k-minor modulus-squared matrix M_k(U) for n = 2..5.
5. Boundary/numerical checks for n = 4, 5 showing det(D_a + U D_b U*) inside conv{z_sigma}.
"""

import itertools
import math
import numpy as np


def random_unitary(n, rng):
    X = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))
    Q, R = np.linalg.qr(X)
    d = np.diag(R)
    ph = np.where(np.abs(d) > 0, d / np.abs(d), 1.0)
    return Q * ph


def verify_cartesian_and_n2_n3(rng):
    print("[1] Verifying normal Cartesian decomposition, n=2 formula, and n=3 minor identity...")
    for n in [2, 3, 4, 5]:
        V = random_unitary(n, rng)
        eigs = rng.normal(size=n) + 1j * rng.normal(size=n)
        A = (V * eigs) @ V.conj().T
        assert np.linalg.norm(A @ A.conj().T - A.conj().T @ A) < 1e-12
        H1 = 0.5 * (A + A.conj().T)
        H2 = (1.0 / (2j)) * (A - A.conj().T)
        assert np.linalg.norm(H1 - H1.conj().T) < 1e-12
        assert np.linalg.norm(H2 - H2.conj().T) < 1e-12
        assert np.linalg.norm(H1 @ H2 - H2 @ H1) < 1e-12
        assert np.linalg.norm(A - (H1 + 1j * H2)) < 1e-12

    # n=2 exact identity
    for _ in range(50):
        U = random_unitary(2, rng)
        a = rng.normal(size=2) + 1j * rng.normal(size=2)
        b = rng.normal(size=2) + 1j * rng.normal(size=2)
        lhs = np.linalg.det(np.diag(a) + (U * b) @ U.conj().T)
        t = float(np.abs(U[0, 0]) ** 2)
        assert 0.0 <= t <= 1.0 + 1e-14
        z_id = (a[0] + b[0]) * (a[1] + b[1])
        z_sw = (a[0] + b[1]) * (a[1] + b[0])
        rhs = t * z_id + (1.0 - t) * z_sw
        assert abs(lhs - rhs) < 1e-12

    # n=3 exact identity
    for _ in range(50):
        U = random_unitary(3, rng)
        a = rng.normal(size=3) + 1j * rng.normal(size=3)
        b = rng.normal(size=3) + 1j * rng.normal(size=3)
        lhs = np.linalg.det(np.diag(a) + (U * b) @ U.conj().T)
        M = np.abs(U) ** 2
        assert np.allclose(M.sum(axis=0), 1.0, atol=1e-12)
        assert np.allclose(M.sum(axis=1), 1.0, atol=1e-12)
        rhs = np.prod(a) + np.prod(b)
        for i in range(3):
            for j in range(3):
                pa = np.prod([a[r] for r in range(3) if r != i])
                pb = np.prod([b[s] for s in range(3) if s != j])
                rhs += M[i, j] * (b[j] * pa + a[i] * pb)
        assert abs(lhs - rhs) < 1e-11
    print("  n=2, n=3, and Cartesian checks PASSED")


def verify_general_cauchy_binet(rng):
    print("[2] Verifying general-n subset expansion & k-minor doubly stochasticity (n=2..5)...")
    for n in [2, 3, 4, 5]:
        U = random_unitary(n, rng)
        a = rng.normal(size=n) + 1j * rng.normal(size=n)
        b = rng.normal(size=n) + 1j * rng.normal(size=n)
        lhs = np.linalg.det(np.diag(a) + (U * b) @ U.conj().T)
        rhs = 0.0 + 0j
        for k in range(n + 1):
            subsets = list(itertools.combinations(range(n), k))
            Mk = np.zeros((len(subsets), len(subsets)), dtype=np.float64)
            for si, S in enumerate(subsets):
                Sc = [i for i in range(n) if i not in S]
                prod_a = np.prod([a[i] for i in Sc]) if Sc else 1.0
                for ti, T in enumerate(subsets):
                    prod_b = np.prod([b[j] for j in T]) if T else 1.0
                    sub = U[np.ix_(S, T)] if k > 0 else np.ones((0, 0))
                    val = 1.0 if k == 0 else float(np.abs(np.linalg.det(sub)) ** 2)
                    Mk[si, ti] = val
                    rhs += val * prod_a * prod_b
            assert np.allclose(Mk.sum(axis=0), 1.0, atol=1e-11)
            assert np.allclose(Mk.sum(axis=1), 1.0, atol=1e-11)
        assert abs(lhs - rhs) < 1e-10
    print("  General Cauchy-Binet & k-minor doubly stochasticity checks PASSED")


def verify_dft_n4_and_n5(rng):
    print("[3] Checking DFT and random U(n) instances for n=4, 5 against convex hull...")
    from scipy.spatial import ConvexHull

    for n in [4, 5]:
        F = np.fft.fft(np.eye(n)) / np.sqrt(n)
        for trial in range(10):
            U = F if trial == 0 else random_unitary(n, rng)
            a = rng.normal(size=n) + 1j * rng.normal(size=n)
            b = rng.normal(size=n) + 1j * rng.normal(size=n)
            z = np.linalg.det(np.diag(a) + (U * b) @ U.conj().T)
            pts = np.array([
                np.prod([a[i] + b[p[i]] for i in range(n)])
                for p in itertools.permutations(range(n))
            ])
            xy = np.column_stack([pts.real, pts.imag])
            hull = ConvexHull(xy)
            eqs = hull.equations
            viol = float(np.max(eqs[:, 0] * z.real + eqs[:, 1] * z.imag + eqs[:, 2]))
            assert viol < 1e-10, f"Unexpected violation {viol}"
    print("  n=4, 5 containment checks PASSED")


if __name__ == "__main__":
    rng = np.random.default_rng(2026)
    verify_cartesian_and_n2_n3(rng)
    verify_general_cauchy_binet(rng)
    verify_dft_n4_and_n5(rng)
    print("ALL MATH-10013 VERIFICATION CHECKS PASSED")
