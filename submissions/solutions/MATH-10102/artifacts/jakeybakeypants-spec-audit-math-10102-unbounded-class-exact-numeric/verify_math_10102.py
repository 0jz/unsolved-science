import math
from fractions import Fraction


def solve_2x2_lyapunov_exact(
    a11: Fraction, a12: Fraction, a21: Fraction, a22: Fraction
) -> tuple[tuple[Fraction, Fraction, Fraction], tuple[Fraction, Fraction], tuple[Fraction, Fraction, Fraction]]:
    """Solve A^T P + P A = -I in exact rational arithmetic (zero approximation)."""
    M = [
        [2 * a11, 2 * a21, Fraction(0), Fraction(-1)],
        [a12, a11 + a22, a21, Fraction(0)],
        [Fraction(0), 2 * a12, 2 * a22, Fraction(-1)],
    ]
    for col in range(3):
        pivot = next((r for r in range(col, 3) if M[r][col] != 0), None)
        if pivot is None:
            raise ValueError("Singular Lyapunov operator")
        M[col], M[pivot] = M[pivot], M[col]
        div = M[col][col]
        for j in range(col, 4):
            M[col][j] /= div
        for r in range(3):
            if r != col and M[r][col] != 0:
                factor = M[r][col]
                for j in range(col, 4):
                    M[r][j] -= factor * M[col][j]
    p11, p12, p22 = M[0][3], M[1][3], M[2][3]
    r11 = 2 * a11 * p11 + 2 * a21 * p12 + 1
    r12 = a12 * p11 + (a11 + a22) * p12 + a21 * p22
    r22 = 2 * a12 * p12 + 2 * a22 * p22 + 1
    minor1 = p11
    minor2 = p11 * p22 - p12 * p12
    return (p11, p12, p22), (minor1, minor2), (r11, r12, r22)


def phi(t: float) -> float:
    return math.exp(-t + 0.5 * t * (math.sin(t) ** 2))


def a_ltv(t: float) -> float:
    return -1.0 + 0.5 * (math.sin(t) ** 2) + 0.5 * t * math.sin(2.0 * t)


def rk4_integrate_scalar(t0: float, t1: float, x0: float, steps: int = 2000) -> float:
    h = (t1 - t0) / steps
    t = t0
    x = x0
    for _ in range(steps):
        k1 = a_ltv(t) * x
        k2 = a_ltv(t + 0.5 * h) * (x + 0.5 * h * k1)
        k3 = a_ltv(t + 0.5 * h) * (x + 0.5 * h * k2)
        k4 = a_ltv(t + h) * (x + h * k3)
        x += (h / 6.0) * (k1 + 2.0 * k2 + 2.0 * k3 + k4)
        t += h
    return x


def main() -> None:
    print("=== MATH-10102 Spec Audit Quantitative Proof ===")
    print("\n[1] Exact-Numeric Verifier & Trivial-Subclass Gaming (LTI Class)")
    lti_cases = [
        ("Hurwitz triangular", Fraction(-2), Fraction(1), Fraction(0), Fraction(-3)),
        ("Hurwitz oscillatory", Fraction(-1), Fraction(3), Fraction(-2), Fraction(-1)),
        ("Hurwitz symmetric", Fraction(-5), Fraction(2), Fraction(2), Fraction(-4)),
    ]
    for label, a11, a12, a21, a22 in lti_cases:
        P, minors, res = solve_2x2_lyapunov_exact(a11, a12, a21, a22)
        assert minors[0] > 0 and minors[1] > 0
        assert res == (Fraction(0), Fraction(0), Fraction(0))
        print(
            f"  {label}: P=({P[0]}, {P[1]}, {P[2]}), "
            f"minors=({minors[0]}, {minors[1]}) > 0, "
            f"exact_residual={res}"
        )

    print("\n[2] Definitional Ambiguity on Smooth Globally Asymptotically Stable LTV ODE")
    print("  ODE: x'(t) = (-1 + 0.5*sin^2(t) + 0.5*t*sin(2t)) * x(t)")
    print("  Exact trajectories: |x(t)| <= exp(-t/2)/phi(t0) * |x(t0)| -> 0 (GAS)")
    for k in [1, 2, 4, 6, 8, 10]:
        t0 = k * math.pi
        t1 = t0 + 0.5 * math.pi
        exact_overshoot = phi(t1) / phi(t0)
        rk4_overshoot = rk4_integrate_scalar(t0, t1, 1.0)
        rel_err = abs(rk4_overshoot - exact_overshoot) / exact_overshoot
        v_upper_at_t0 = math.exp(t0)
        print(
            f"  k={k:2d}: overshoot |x(t0+pi/2)|/|x(t0)| = {exact_overshoot:12.4e} "
            f"(RK4 rel_err={rel_err:.2e}), V_nondecrescent(t0,1) = {v_upper_at_t0:10.4e}"
        )

    max_overshoot = phi(10.5 * math.pi) / phi(10.0 * math.pi)
    print(
        f"\nConclusion: Overshoot reaches {max_overshoot:.4e} at k=10 and diverges as k->inf."
    )
    print(
        "  - Under decrescent classical Lyapunov bounds (c1*x^p <= V <= c2*x^p, V'<=0),"
    )
    print(
        "    necessary condition FAILS despite global asymptotic stability."
    )
    print(
        "  - Under non-decrescent V(t,x) = x^2 * exp(t*cos^2(t)) (V>=x^2, V'=-V<=-x^2),"
    )
    print(
        "    necessary & sufficient condition HOLDS for the exact same ODE."
    )


if __name__ == "__main__":
    main()
