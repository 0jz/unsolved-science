from fractions import Fraction
import math


def normal_cdf(x: float) -> float:
    return 0.5 * math.erfc(-x / math.sqrt(2.0))


def check_underspecified_coboundary() -> None:
    # X_n = Y_n - Y_{n-1}, with Y_n iid Uniform({-1, +1}).
    # Verify exact 1-dependence (phi(n) = 0 for n >= 2) over all 16 tuples.
    counts_x1 = {-2: Fraction(0), 0: Fraction(0), 2: Fraction(0)}
    counts_x3 = {-2: Fraction(0), 0: Fraction(0), 2: Fraction(0)}
    joint = {(a, b): Fraction(0) for a in (-2, 0, 2) for b in (-2, 0, 2)}
    w = Fraction(1, 16)
    for y0 in (-1, 1):
        for y1 in (-1, 1):
            for y2 in (-1, 1):
                for y3 in (-1, 1):
                    x1 = y1 - y0
                    x3 = y3 - y2
                    counts_x1[x1] += w
                    counts_x3[x3] += w
                    joint[(x1, x3)] += w

    max_phi_diff = max(
        abs(joint[(a, b)] - counts_x1[a] * counts_x3[b])
        for a in (-2, 0, 2)
        for b in (-2, 0, 2)
    )
    assert max_phi_diff == 0, "Expected exact 1-dependence (phi(2) = 0)"

    # S_n = Y_n - Y_0 has exact law {-2: 1/4, 0: 1/2, +2: 1/4} and Var(S_n) = 2.
    var_sn = Fraction(1, 4) * 4 + Fraction(1, 2) * 0 + Fraction(1, 4) * 4
    assert var_sn == 2

    # Exact KS distance lower bound at x = 0: |F_n(0) - Phi(0)| = |0.75 - 0.50| = 0.25.
    ks_at_zero = abs(0.75 - normal_cdf(0.0))
    print("[1] Underspecified statement counterexample (X_n = Y_n - Y_{n-1}):")
    print(f"    exact max |P(X_1=a, X_3=b) - P(X_1=a)P(X_3=b)| = {max_phi_diff}")
    print(f"    exact Var(S_n) for all n >= 1 = {var_sn} (bounded, does not diverge)")
    print(f"    exact KS lower bound |F_n(0) - Phi(0)| = {ks_at_zero:.6f} for all n >= 1")


def check_finite_horizon_verifier_gap() -> None:
    # Stationary 2-state Markov chain Z_t in {-1, +1} with flip prob eps = 1/100000.
    eps = Fraction(1, 100000)
    rho = 1 - 2 * eps
    print("\n[2] Finite-horizon exact_numeric_verifier vs asymptotic CLT gap:")
    print(f"    2-state stationary Markov chain, eps = {eps}, phi(n) = (1/2)*({rho})^n -> 0")
    print(f"    asymptotic sigma_n^2 / n -> (1 - eps)/eps = {float((1 - eps) / eps):.1f} (CLT holds)")

    for n in (10, 50, 100, 500):
        var_sn = Fraction(n)
        rho_pow = rho
        for k in range(1, n):
            var_sn += 2 * (n - k) * rho_pow
            rho_pow *= rho

        p_extreme = Fraction(1, 2) * ((1 - eps) ** (n - 1))
        phi_n = Fraction(1, 2) * (rho ** n)
        mn = n / math.sqrt(float(var_sn))
        ks_lb = float(p_extreme) - normal_cdf(-mn)
        print(
            f"    n={n:3d}: phi(n)={float(phi_n):.6f}, "
            f"P(S_n=+-n)={float(2 * p_extreme):.6f}, "
            f"n/sigma_n={mn:.6f}, exact KS >= {ks_lb:.6f}"
        )
        assert ks_lb > 0.33, f"Expected large finite-horizon KS gap at n={n}"


if __name__ == "__main__":
    check_underspecified_coboundary()
    check_finite_horizon_verifier_gap()
