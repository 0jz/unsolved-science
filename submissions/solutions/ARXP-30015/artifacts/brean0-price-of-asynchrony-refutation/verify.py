#!/usr/bin/env python3
"""
Exact Stdlib Verifier for ARXP-30015, Open Problem 6.1 ("Price of Asynchrony").

Paper:
  Seven open problems in applied combinatorics (arXiv:2303.11464v1),
  Section 6: Price of Asynchrony (Sections/ratfish.tex, lines 46-78),
  Open Problem 6.1 (line 75-77).

Problem Statement (verbatim from Sections/ratfish.tex, line 76):
  "Let M be a n x n real matrix with p(M) = lambda < 1 partitioned into an
   l x l array of blocks. Is it the case that for all elements delta of
   [k]^{l x l} with zero diagonals, rho(M^{(delta)}) <= lambda^{1/(k+1)}?
   If not, is there some function f : (0,1) x N -> (0,1) such that
   rho(M^{(delta)}) <= f(lambda, k)?"

Definition Checks in ratfish.tex:
  1. p(M) is a typographical slip for the spectral radius rho(M), confirmed by
     lines 34, 48, 52, 67, 142, 148 (all using rho(M) in the exact same context).
     (We also note the behavior under ||M||_infty and ||M||_2 in a side check.)
  2. M^{(delta, kappa)} (line 49) maps (x^{(kappa)}, ..., x^{(0)}) in R^{(kappa+1)n}
     to (x^{(kappa+1)}, ..., x^{(1)}) where
       x_i^{(kappa+1)} = sum_j M_{ij} x_j^{(kappa - delta_{ji})},
     for kappa >= max_{i,j} delta_{ij}. By Lemma 6.1 (line 52), rho(M^{(delta, kappa)})
     is independent of kappa >= max(delta), denoted rho(M^{(delta)}).

Proof Summary (Refutation of BOTH parts of Open Problem 6.1):
  We construct an explicit 2x2 parametric counterexample family (n = l = 2,
  1x1 blocks) with SYMMETRIC positive off-diagonal delay matrix
    delta(k) = [[0, k], [k, 0]]   (so delta_{ij} = delta_{ji}, diag = 0, off-diag = k)
  for ANY rational lambda in (0, 1), ANY integer k >= 1, and ANY integer m >= 3
  satisfying lambda * (2*m - lambda) > 1:
    nu = (m - lambda) / ((2*m - lambda) * m^(2*k - 1) - 1)
    M(lambda, k, m) = [[lambda - m, 1], [(lambda - m)*(m + nu) - lambda*nu, m + nu]]
  - Exact Cayley-Hamilton identity (M - lambda*I_2)(M - nu*I_2) = 0 and
    M * [1, m]^T = lambda * [1, m]^T prove the complex spectrum of M is {lambda, nu}
    with 0 < nu < lambda < 1, so rho(M) = lambda.
  - For every kappa >= k, v^{(kappa)} = (m^kappa v_0, ..., v_0) != 0 with
    v_0 = [1, m^k * (2*m - lambda)]^T satisfies M^{(delta, kappa)} v^{(kappa)} = m * v^{(kappa)},
    so rho(M^{(delta)}) >= m.
  - Specialization at lambda = 1/5, k = 1, m = 3 gives:
    M_0 = [[-14/5, 1], [-1827/205, 130/41]], rho(M_0) = 1/5 < 1,
    rho(M_0^{(delta_0)}) >= 3 > 1 > (1/5)^{1/2}, refuting Part 1.
  - Because m can be chosen arbitrarily large for EVERY rational lambda in (0, 1)
    and EVERY k >= 1, sup_{M, delta} rho(M^{(delta)}) = +infinity at every (lambda, k),
    refuting Part 2 (not only no f : (0,1) x N -> (0,1), but no f : (0,1) x N -> R).
  - We also verify an ultra-minimal auxiliary witness M_A = (1/5)[[13, 14], [-12, -13]]
    satisfying M_A^2 = (1/25) I_2 (rho(M_A) = 1/5) and delta_A = [[0, 1], [0, 0]]
    with integer eigenvector (-3, 6, 1, -2)^T for eigenvalue mu = -3.

Explicit Scope:
  ONLY Open Problem 6.1 (Section 6, Price of Asynchrony) of arXiv:2303.11464v1 is
  addressed and refuted. Sections 1-5 and Section 7 are NOT addressed or claimed.
"""

from __future__ import annotations

from fractions import Fraction
import math
import sys
from typing import Sequence


def mat_mul(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
    rows, inner, cols = len(A), len(B), len(B[0])
    return [
        [sum((A[i][r] * B[r][j] for r in range(inner)), Fraction(0)) for j in range(cols)]
        for i in range(rows)
    ]


def mat_vec(A: list[list[Fraction]], v: Sequence[Fraction]) -> list[Fraction]:
    return [sum((A[i][j] * v[j] for j in range(len(v))), Fraction(0)) for i in range(len(A))]


def mat_sub_scalar(A: list[list[Fraction]], s: Fraction) -> list[list[Fraction]]:
    n = len(A)
    return [
        [A[i][j] - (s if i == j else Fraction(0)) for j in range(n)]
        for i in range(n)
    ]


def is_zero_mat(A: list[list[Fraction]]) -> bool:
    return all(entry == 0 for row in A for entry in row)


def build_async_operator(
    M: list[list[Fraction]],
    delta: list[list[int]],
    kappa: int,
    use_ji: bool = True,
) -> list[list[Fraction]]:
    """
    Build the exact (kappa+1)*n x (kappa+1)*n matrix M^{(delta, kappa)} from ratfish.tex line 49.
    Block slot s in {0, ..., kappa} holds x^{(kappa - s)}.
    Top block (s = 0) computes x_i^{(kappa+1)} = sum_j M_{ij} x_j^{(kappa - delta_{ji})}.
    Shift blocks (1 <= s <= kappa) copy x^{(kappa + 1 - s)} = slot (s - 1).
    """
    n = len(M)
    assert len(delta) == n and all(len(row) == n for row in delta)
    assert all(delta[i][i] == 0 for i in range(n))
    assert all(0 <= delta[i][j] <= kappa for i in range(n) for j in range(n))
    dim = (kappa + 1) * n
    op = [[Fraction(0) for _ in range(dim)] for _ in range(dim)]
    for i in range(n):
        for j in range(n):
            d = delta[j][i] if use_ji else delta[i][j]
            op[i][d * n + j] += M[i][j]
    for s in range(1, kappa + 1):
        for i in range(n):
            op[s * n + i][(s - 1) * n + i] = Fraction(1)
    return op


def det_small(A: list[list[Fraction]]) -> Fraction:
    """Exact determinant via Bareiss-style / Laplace expansion for small matrices."""
    n = len(A)
    if n == 1:
        return A[0][0]
    if n == 2:
        return A[0][0] * A[1][1] - A[0][1] * A[1][0]
    total = Fraction(0)
    for j in range(n):
        if A[0][j] == 0:
            continue
        minor = [[A[r][c] for c in range(n) if c != j] for r in range(1, n)]
        sign = Fraction(1 if j % 2 == 0 else -1)
        total += sign * A[0][j] * det_small(minor)
    return total


def verify_parametric_instance(lam: Fraction, k: int, m: int, kappas: Sequence[int]) -> None:
    """Verify every hypothesis and conclusion for M(lam, k, m) and delta(k)."""
    assert Fraction(0) < lam < Fraction(1), f"Need 0 < lam < 1, got {lam}"
    assert k >= 1, f"Need k >= 1, got {k}"
    assert m >= 3, f"Need m >= 3, got {m}"
    assert lam * (2 * m - lam) > 1, f"Need lam*(2m - lam) > 1 for lam={lam}, m={m}"

    denom = (2 * m - lam) * (m ** (2 * k - 1)) - 1
    assert denom > 0
    nu = (m - lam) / denom
    assert Fraction(0) < nu < lam < Fraction(1), f"Failed 0 < nu < lam < 1: nu={nu}, lam={lam}"

    a = lam - m
    b = Fraction(1)
    d = m + nu
    c = a * d - lam * nu
    M = [[a, b], [c, d]]

    # 1. Exact Cayley-Hamilton factorization: (M - lam*I)(M - nu*I) = 0
    prod = mat_mul(mat_sub_scalar(M, lam), mat_sub_scalar(M, nu))
    assert is_zero_mat(prod), f"(M - lam I)(M - nu I) != 0: {prod}"

    # 2. Exact nonzero eigenvector for eigenvalue lam: u = [1, m]
    u = [Fraction(1), Fraction(m)]
    Mu = mat_vec(M, u)
    assert Mu == [lam * u[0], lam * u[1]], f"M u != lam u: {Mu}"

    # Thus over C, every eigenvalue mu satisfies (mu - lam)(mu - nu) = 0,
    # so spectrum(M) = {lam, nu} subset (0, lam], and rho(M) = lam < 1.

    # 3. Symmetric positive off-diagonal delay matrix delta(k) in [k]^{2x2}
    delta = [[0, k], [k, 0]]
    assert delta[0][0] == 0 and delta[1][1] == 0
    assert delta[0][1] == k and delta[1][0] == k
    assert delta == [[delta[j][i] for j in range(2)] for i in range(2)]  # symmetric

    # 4. Exact asynchronous eigenvector for every kappa >= k
    v0 = [Fraction(1), Fraction(m ** k) * (2 * m - lam)]
    for kappa in kappas:
        assert kappa >= k
        op_ji = build_async_operator(M, delta, kappa, use_ji=True)
        op_ij = build_async_operator(M, delta, kappa, use_ji=False)
        assert op_ji == op_ij, "Symmetric delta must make delta_ji and delta_ij identical"

        v_hist: list[Fraction] = []
        for s in range(kappa + 1):
            scale = Fraction(m ** (kappa - s))
            v_hist.extend([scale * v0[0], scale * v0[1]])

        assert any(coord != 0 for coord in v_hist)
        Mv = mat_vec(op_ji, v_hist)
        expected = [m * coord for coord in v_hist]
        assert Mv == expected, f"Failed eigenvalue check at kappa={kappa}"


def verify_concrete_witness_1() -> None:
    """Verify specialization lam = 1/5, k = 1, m = 3 with full 4x4 determinant check."""
    lam = Fraction(1, 5)
    k = 1
    m = 3
    nu = Fraction(7, 41)
    M0 = [[Fraction(-14, 5), Fraction(1)], [Fraction(-1827, 205), Fraction(130, 41)]]
    delta0 = [[0, 1], [1, 0]]

    # Check formula match
    assert nu == (m - lam) / ((2 * m - lam) * m - 1)
    assert M0[0][0] == lam - m
    assert M0[1][1] == m + nu
    assert M0[1][0] == M0[0][0] * M0[1][1] - lam * nu

    verify_parametric_instance(lam, k, m, kappas=[1, 2, 3, 4, 5])

    # Explicitly check the 4x4 matrix M0^{(delta0, 1)} on integer vector [15, 261, 5, 87]
    op1 = build_async_operator(M0, delta0, kappa=1, use_ji=True)
    expected_op1 = [
        [Fraction(-14, 5), Fraction(0), Fraction(0), Fraction(1)],
        [Fraction(0), Fraction(130, 41), Fraction(-1827, 205), Fraction(0)],
        [Fraction(1), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(1), Fraction(0), Fraction(0)],
    ]
    assert op1 == expected_op1
    v_int = [Fraction(15), Fraction(261), Fraction(5), Fraction(87)]
    assert mat_vec(op1, v_int) == [Fraction(3) * x for x in v_int]
    assert det_small(mat_sub_scalar(op1, Fraction(3))) == Fraction(0)

    # Confirm rho(M0^{(delta0)}) >= 3 > 1 > (1/5)^{1/2} (squared: 9 > 1 > 1/5)
    assert Fraction(m) ** (k + 1) > 1 > lam


def verify_witness_2_involution() -> None:
    """
    Verify ultra-minimal auxiliary witness M_A = (1/5)[[13, 14], [-12, -13]],
    satisfying M_A^2 = (1/25) I_2, with delta_A = [[0, 1], [0, 0]] and mu = -3.
    """
    MA = [[Fraction(13, 5), Fraction(14, 5)], [Fraction(-12, 5), Fraction(-13, 5)]]
    MA2 = mat_mul(MA, MA)
    assert MA2 == [[Fraction(1, 25), Fraction(0)], [Fraction(0), Fraction(1, 25)]]

    # Explicit eigenvector for eigenvalue +1/5
    u = [Fraction(7), Fraction(-6)]
    assert mat_vec(MA, u) == [Fraction(1, 5) * x for x in u]

    # Check both delta_A (use_ji=True gives v0=[1,-2]) and delta_A^T (use_ji=False gives v0=[1,6])
    delta_A = [[0, 1], [0, 0]]
    for kappa in [1, 2, 3, 4]:
        op = build_async_operator(MA, delta_A, kappa=kappa, use_ji=True)
        v0 = [Fraction(1), Fraction(-2)]
        v_hist = []
        for s in range(kappa + 1):
            scale = Fraction((-3) ** (kappa - s))
            v_hist.extend([scale * v0[0], scale * v0[1]])
        assert mat_vec(op, v_hist) == [Fraction(-3) * x for x in v_hist]

        op_T = build_async_operator(MA, delta_A, kappa=kappa, use_ji=False)
        v0_T = [Fraction(1), Fraction(6)]
        v_hist_T = []
        for s in range(kappa + 1):
            scale = Fraction((-3) ** (kappa - s))
            v_hist_T.extend([scale * v0_T[0], scale * v0_T[1]])
        assert mat_vec(op_T, v_hist_T) == [Fraction(-3) * x for x in v_hist_T]


def verify_norm_interpretations_side_note() -> None:
    """
    Check why p(M) in ratfish.tex line 76 means rho(M) and also check ||M||_2:
      - Under ||M||_infty < 1 (or ||M||_1 < 1), rho(M^{(delta)}) <= ||M||^{1/(k+1)}
        always holds by elementary max-norm induction.
      - Under ||M||_2 < 1, rho(M^{(delta)}) can STILL exceed 1: for the orthogonal
        scaled rotation M_R = (19/100)[[-3, 4], [-4, -3]] (so M_R^T M_R = (19/20)^2 I_2,
        ||M_R||_2 = rho(M_R) = 19/20 < 1) and delta = [[0, 1], [0, 0]], the
        characteristic polynomial of M_R^{(delta, 1)} changes sign between -6/5 and -13/10,
        yielding a real eigenvalue mu < -6/5, hence rho(M_R^{(delta)}) > 6/5 > 1.
    """
    MR = [[Fraction(-57, 100), Fraction(76, 100)], [Fraction(-76, 100), Fraction(-57, 100)]]
    MR_T = [[MR[j][i] for j in range(2)] for i in range(2)]
    assert mat_mul(MR_T, MR) == [[Fraction(361, 400), Fraction(0)], [Fraction(0), Fraction(361, 400)]]
    delta = [[0, 1], [0, 0]]
    op = build_async_operator(MR, delta, kappa=1, use_ji=True)
    # det(mu I_4 - op) = mu * ((mu + 57/100)^2 * mu + 5776/10000)
    p_left = det_small(mat_sub_scalar(op, Fraction(-13, 10)))
    p_right = det_small(mat_sub_scalar(op, Fraction(-6, 5)))
    # At -13/10: (-13/10) * (-11517/100000) > 0; at -6/5: (-6/5) * (+2533/25000) < 0
    assert p_left > 0 and p_right < 0


def main() -> int:
    print("=== ARXP-30015 Open Problem 6.1 Exact Rational Verifier ===")
    print("Scope: Section 6 (Price of Asynchrony, Sections/ratfish.tex) ONLY.")

    verify_concrete_witness_1()
    print("[PASS] Witness 1 (lam=1/5, k=1, m=3, symmetric delta=[[0,1],[1,0]]): "
          "rho(M0) = 1/5 < 1, rho(M0^{(delta0)}) >= 3 > 1 > (1/5)^{1/2}.")

    verify_witness_2_involution()
    print("[PASS] Witness 2 (M_A^2 = (1/25) I_2, delta_A=[[0,1],[0,0]]): "
          "rho(M_A) = 1/5 < 1, rho(M_A^{(delta_A)}) >= 3 > 1 (both delta_ji and delta_ij).")

    # Extensive parametric grid refuting Part 2 for small, medium, and near-1 lambda and various k, m
    grid_lambdas = [
        Fraction(1, 100),
        Fraction(1, 20),
        Fraction(1, 5),
        Fraction(1, 3),
        Fraction(1, 2),
        Fraction(2, 3),
        Fraction(9, 10),
        Fraction(99, 100),
    ]
    grid_ks = [1, 2, 3, 5]
    tested = 0
    for lam in grid_lambdas:
        q = lam.denominator
        m_min = max(3, math.ceil(1 / lam) + 1)
        for k in grid_ks:
            for m in (m_min, m_min + 5, max(m_min + 20, q + 10)):
                verify_parametric_instance(lam, k, m, kappas=[k, k + 2])
                tested += 1
    print(f"[PASS] Parametric family M(lam, k, m) verified on {tested} exact instances "
          "(0 < nu < lam < 1, Cayley-Hamilton, exact eigenvector for m >= 3).")

    verify_norm_interpretations_side_note()
    print("[PASS] Operator-2-norm side note verified: ||M_R||_2 = 19/20 < 1 gives real root in (-1.3, -1.2).")

    print("ALL CHECKS PASSED: Open Problem 6.1 Parts 1 and 2 are both definitively FALSE.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
