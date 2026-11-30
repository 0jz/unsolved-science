r"""Independent computational verification for MATH-10202 (Brouwer's Laplacian Conjecture).

Verifies the main theorems and key lemmas of Pravesh K. Kothari and Stefan Tudose,
"On Brouwer's Laplacian conjecture" (arXiv:2606.12197, June 10, 2026):
  - Theorem 1.2 (Grone-Merris-Bai): sum_{i=1}^k lambda_i <= sum_{i=1}^k d'_i
  - Theorem 3.1 (Brouwer's Conjecture, \label{thm:brouwer}):
        sum_{i=1}^k lambda_i <= m + k*(k+1)/2
  - Lemma 3.2 (\label{lem:nuclearnormresult}):
        ||L_H - |K| C||_* <= |K| * |S| for split graphs H = (K, S)
  - Lemma 3.3 (\label{lem:traceresult}):
        tr(Q (L_H - |K| I_n)) <= E(K, S) for orthogonal projections Q with Q 1 = 0
  - Lemma 5.2 (\label{lem:keyidentityprop}):
        (1/4) sum_{i != j} [(P_ii + P_jj - 2 P_ij)^2 - (P_ii - P_jj)^2] = k*(k+1)
  - Lemma 5.3 (\label{lem:minequalityprop}):
        sum_{i != j} (1 - |M_ij|)^2 >= (2/n) ||v||^2
  - Lemma 5.5 (\label{lem:final}):
        |<x, v>| <= sum_{i < j} (1 - |M_ij|) |x_i - x_j|
"""

import numpy as np


def laplacian(A: np.ndarray) -> np.ndarray:
    return np.diag(A.sum(axis=1)) - A


def laplacian_eigs_desc(A: np.ndarray) -> np.ndarray:
    L = laplacian(A)
    eigs = np.linalg.eigvalsh(L)
    return np.sort(eigs)[::-1]


def conjugate_degrees(A: np.ndarray) -> np.ndarray:
    n = A.shape[0]
    degs = A.sum(axis=1).astype(int)
    return np.array([int(np.sum(degs >= k)) for k in range(1, n + 1)], dtype=float)


def random_split_graph(rng: np.random.Generator, r: int, s: int, p: float = 0.5):
    n = r + s
    A = np.zeros((n, n), dtype=float)
    # Clique on K = {0, ..., r-1}
    for i in range(r):
        for j in range(i + 1, r):
            A[i, j] = A[j, i] = 1.0
    # Cut edges between K and S = {r, ..., n-1}
    cut = 0
    for i in range(r):
        for j in range(r, n):
            if rng.random() < p:
                A[i, j] = A[j, i] = 1.0
                cut += 1
    return A, cut


def random_proj_perp_ones(rng: np.random.Generator, n: int, k: int) -> np.ndarray:
    # Build orthonormal basis of 1^\perp (dimension n-1)
    X = rng.normal(size=(n, k))
    X = X - X.mean(axis=0, keepdims=True)
    Q, _ = np.linalg.qr(X)
    return Q @ Q.T


def main():
    rng = np.random.default_rng(20260610)
    tol = 1e-9

    # 1. Verify Theorem 3.1 (Brouwer) and Theorem 1.2 (GMB) on named + 300 random graphs
    n_graphs = 0
    max_brouwer_excess = -1e9
    max_gmb_excess = -1e9

    # Named graphs: K_6, C_7, Petersen graph, K_{3,3}, threshold graph
    named = []
    # K_6
    K6 = np.ones((6, 6)) - np.eye(6)
    named.append(("K_6", K6))
    # C_7
    C7 = np.zeros((7, 7))
    for i in range(7):
        C7[i, (i + 1) % 7] = C7[(i + 1) % 7, i] = 1.0
    named.append(("C_7", C7))
    # Petersen graph (10 vertices, 15 edges)
    P10 = np.zeros((10, 10))
    for i in range(5):
        P10[i, (i + 1) % 5] = P10[(i + 1) % 5, i] = 1.0
        P10[i, i + 5] = P10[i + 5, i] = 1.0
        P10[5 + i, 5 + (i + 2) % 5] = P10[5 + (i + 2) % 5, 5 + i] = 1.0
    named.append(("Petersen", P10))
    # K_{3,3}
    K33 = np.zeros((6, 6))
    for i in range(3):
        for j in range(3, 6):
            K33[i, j] = K33[j, i] = 1.0
    named.append(("K_{3,3}", K33))

    for name, A in named:
        eigs = laplacian_eigs_desc(A)
        d_conj = conjugate_degrees(A)
        m = int(A.sum() // 2)
        n = A.shape[0]
        for k in range(1, n + 1):
            lhs = float(np.sum(eigs[:k]))
            brouwer_rhs = m + k * (k + 1) / 2
            gmb_rhs = float(np.sum(d_conj[:k]))
            assert lhs <= brouwer_rhs + tol, f"Brouwer violated on {name} k={k}"
            assert lhs <= gmb_rhs + tol, f"GMB violated on {name} k={k}"
            max_brouwer_excess = max(max_brouwer_excess, lhs - brouwer_rhs)
            max_gmb_excess = max(max_gmb_excess, lhs - gmb_rhs)
        n_graphs += 1

    for _ in range(300):
        n = int(rng.integers(4, 15))
        p = float(rng.uniform(0.1, 0.9))
        M = rng.random((n, n))
        A = ((M < p) & (np.triu(np.ones((n, n)), 1) > 0)).astype(float)
        A = A + A.T
        eigs = laplacian_eigs_desc(A)
        d_conj = conjugate_degrees(A)
        m = int(A.sum() // 2)
        for k in range(1, n + 1):
            lhs = float(np.sum(eigs[:k]))
            brouwer_rhs = m + k * (k + 1) / 2
            gmb_rhs = float(np.sum(d_conj[:k]))
            assert lhs <= brouwer_rhs + tol
            assert lhs <= gmb_rhs + tol
            max_brouwer_excess = max(max_brouwer_excess, lhs - brouwer_rhs)
            max_gmb_excess = max(max_gmb_excess, lhs - gmb_rhs)
        n_graphs += 1

    print(f"[PASS] Theorem 3.1 (Brouwer) & Theorem 1.2 (GMB) verified on {n_graphs} graphs "
          f"(max Brouwer excess={max_brouwer_excess:.3e}, max GMB excess={max_gmb_excess:.3e})")

    # 2. Verify Lemma 3.2 (Centered Split Graph Nuclear Norm Bound) & Lemma 3.3 (Trace Inequality)
    max_nuc_excess = -1e9
    max_tr_excess = -1e9
    for _ in range(200):
        r = int(rng.integers(1, 8))
        s = int(rng.integers(1, 8))
        n = r + s
        p = float(rng.uniform(0.0, 1.0))
        A, cut = random_split_graph(rng, r, s, p)
        L = laplacian(A)
        C = np.eye(n) - np.ones((n, n)) / n
        # Lemma 3.2: ||L_H - r C||_* <= r * s
        nuc = float(np.sum(np.linalg.svd(L - r * C, compute_uv=False)))
        assert nuc <= r * s + tol, f"Lemma 3.2 violated: {nuc} > {r * s}"
        max_nuc_excess = max(max_nuc_excess, nuc - r * s)
        # Lemma 3.3: tr(Q (L_H - r I_n)) <= E(K, S)
        if n >= 2:
            q = int(rng.integers(1, n))
            Q = random_proj_perp_ones(rng, n, q)
            tr_val = float(np.trace(Q @ (L - r * np.eye(n))))
            assert tr_val <= cut + tol, f"Lemma 3.3 violated: {tr_val} > {cut}"
            max_tr_excess = max(max_tr_excess, tr_val - cut)

    print(f"[PASS] Lemma 3.2 (nuclear norm) & Lemma 3.3 (split trace) verified on 200 split graphs "
          f"(max nuc excess={max_nuc_excess:.3e}, max tr excess={max_tr_excess:.3e})")

    # 3. Verify Lemma 5.2 (Projection Identity), Lemma 5.3 (M-inequality), Lemma 5.5 (Routing Inequality)
    max_id_err = 0.0
    max_m_deficit = -1e9
    max_route_deficit = -1e9
    for _ in range(100):
        n = int(rng.integers(4, 13))
        k = int(rng.integers(1, n))
        P = random_proj_perp_ones(rng, n, k)
        C = np.eye(n) - np.ones((n, n)) / n
        # Lemma 5.2
        diag = np.diag(P)
        a = diag[:, None] + diag[None, :] - 2.0 * P
        diff = diag[:, None] - diag[None, :]
        lhs_id = 0.25 * float(np.sum((a ** 2 - diff ** 2) * (1.0 - np.eye(n))))
        rhs_id = float(k * (k + 1))
        err = abs(lhs_id - rhs_id)
        assert err < 1e-9, f"Lemma 5.2 error {err}"
        max_id_err = max(max_id_err, err)
        # M matrix
        M = (a - 1.0) * (1.0 - np.eye(n))
        v = C @ (M @ np.ones(n))
        # Lemma 5.3: sum_{i != j} (1 - |M_ij|)^2 >= (2/n) ||v||^2
        lhs_m = float(np.sum(((1.0 - np.abs(M)) ** 2) * (1.0 - np.eye(n))))
        rhs_m = (2.0 / n) * float(np.dot(v, v))
        assert lhs_m + tol >= rhs_m, f"Lemma 5.3 violated: {lhs_m} < {rhs_m}"
        max_m_deficit = max(max_m_deficit, rhs_m - lhs_m)
        # Lemma 5.5: |<x, v>| <= sum_{i < j} (1 - |M_ij|) |x_i - x_j|
        for x in (v, rng.normal(size=n)):
            lhs_r = abs(float(np.dot(x, v)))
            rhs_r = 0.5 * float(np.sum((1.0 - np.abs(M)) * np.abs(x[:, None] - x[None, :]) * (1.0 - np.eye(n))))
            assert lhs_r <= rhs_r + tol, f"Lemma 5.5 violated: {lhs_r} > {rhs_r}"
            max_route_deficit = max(max_route_deficit, lhs_r - rhs_r)

    print(f"[PASS] Lemmas 5.2, 5.3, 5.5 verified on 100 random rank-k projections "
          f"(max id err={max_id_err:.3e}, max M deficit={max_m_deficit:.3e}, max route deficit={max_route_deficit:.3e})")
    print("ALL MATH-10202 VERIFICATION CHECKS PASSED.")


if __name__ == "__main__":
    main()
