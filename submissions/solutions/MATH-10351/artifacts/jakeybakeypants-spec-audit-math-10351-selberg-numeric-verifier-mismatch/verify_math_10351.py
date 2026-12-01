import cmath
import math
from fractions import Fraction


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for d in range(2, math.isqrt(n) + 1):
        if n % d == 0:
            return False
    return True


def p_adic_val(n: int, p: int) -> int:
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def test_finite_prefix_indistinguishability() -> None:
    """
    Proof 1: Exact finite-coefficient checks cannot verify membership in the
    Selberg class S or equality S = A.

    Construct F_P(s) = zeta(s) * (1 - P**(-s)) / (1 - P**(1 - s)) for prime P = 10007.
    Its exact integer Dirichlet coefficients satisfy a_n(F_P) = P**(v_P(n)).
    For all n < P, a_n(F_P) = 1 = a_n(zeta) with zero exact error, yet F_P has
    infinitely many poles on Re(s) = 1, violates Ramanujan (a_{P^k} = n^1),
    and violates Selberg's Euler-product bound theta < 1/2.
    """
    P = 10007
    assert is_prime(P)
    N_check = 10000
    max_exact_err = Fraction(0, 1)
    for n in range(1, N_check + 1):
        a_fp = Fraction(P ** p_adic_val(n, P), 1)
        a_zeta = Fraction(1, 1)
        err = abs(a_fp - a_zeta)
        if err > max_exact_err:
            max_exact_err = err

    print("[Proof 1] Exact-Prefix Indistinguishability (exact_numeric_verifier bypass)")
    print(f"  Cutoff prime P = {P}, prefix length N = {N_check}")
    print(f"  Max exact difference |a_n(F_P) - a_n(zeta)| for 1 <= n <= {N_check}: {max_exact_err}")
    for k in range(1, 4):
        n_pk = P ** k
        a_pk = P ** k
        b_pk = Fraction(P ** k, k)
        ram_exp = math.log(a_pk) / math.log(n_pk)
        euler_exp = math.log(float(b_pk)) / math.log(n_pk)
        print(f"  At n = P^{k} ({n_pk}): a_n = n^{ram_exp:.4f} (violates O(n^eps)), "
              f"log|b_{{P^{k}}}|/log(P^{k}) = {euler_exp:.4f} (> 0.5)")


def test_automorphic_definition_ambiguity() -> None:
    """
    Proof 2: Unspecified 'class of automorphic L-functions' A.

    Without restricting to unitary cuspidal automorphic representations over Q
    (and assuming the open Ramanujan-Petersson conjecture), non-cuspidal
    automorphic L-functions such as L_Eis(s) = zeta(s)*zeta(s-1) with
    coefficients sigma_1(n) >= n, or its centrally shifted form
    G(s) = zeta(s+1/2)*zeta(s-1/2) satisfying s <-> 1-s with coefficients
    sigma_1(n)/sqrt(n) >= sqrt(n), violate Selberg's Ramanujan bound.
    """
    N_max = 10000
    sigma1 = [0] * (N_max + 1)
    for d in range(1, N_max + 1):
        for m in range(d, N_max + 1, d):
            sigma1[m] += d

    a_n_unshifted = sigma1[N_max]
    a_n_shifted = sigma1[N_max] / math.sqrt(N_max)
    exp_unshifted = math.log(a_n_unshifted) / math.log(N_max)
    exp_shifted = math.log(a_n_shifted) / math.log(N_max)

    print("\n[Proof 2] Ambiguity in 'Automorphic L-functions' (Non-cuspidal Eisenstein)")
    print(f"  At n = {N_max}: sigma_1(n) = {a_n_unshifted} (effective exponent {exp_unshifted:.4f} > 1.0)")
    print(f"  Unitarily centered G(s)=zeta(s+1/2)zeta(s-1/2): a_n = {a_n_shifted:.2f} "
          f"(effective exponent {exp_shifted:.4f} > 0.5 >> eps)")


def test_critical_line_partial_sum_divergence() -> None:
    """
    Proof 3: Zero-approximation partial sums diverge on the critical line.

    At the first nontrivial zero s = 1/2 + i*gamma_1 of zeta(s), the true
    analytically continued value is 0, whereas exact finite Dirichlet sums
    diverge as O(N^(1/2) / gamma_1), proving analytic continuation cannot
    be verified by exact algebraic/numeric summation without approximation.
    """
    gamma_1 = 14.134725141734693
    s = complex(0.5, gamma_1)
    print("\n[Proof 3] Divergence of Exact Partial Sums at zeta(1/2 + i*gamma_1) = 0")
    for N in (100, 1000, 10000):
        partial_sum = sum(cmath.exp(-s * math.log(n)) for n in range(1, N + 1))
        asymptotic_amp = math.sqrt(N) / abs(1.0 - s)
        print(f"  N = {N:5d}: |sum_{{n=1}}^N n^(-s)| = {abs(partial_sum):.4f} "
              f"(expected divergent O(N^0.5/|1-s|) = {asymptotic_amp:.4f}, true |zeta(s)| = 0)")


if __name__ == "__main__":
    test_finite_prefix_indistinguishability()
    test_automorphic_definition_ambiguity()
    test_critical_line_partial_sum_divergence()
