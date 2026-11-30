"""Exact algebraic checks accompanying the proof in SOLUTION.md."""

from sympy import Rational, S, diff, exp, factorial, log, simplify, symbols


def check_equal(label, left, right):
    residual = simplify(left - right)
    if residual != 0:
        raise AssertionError(f"{label}: {residual}")


def check_upper_comparison():
    m, t, y, z = symbols("m t y z", positive=True)
    inverse = 1 / (exp(y / m) - 1)
    check_equal("inverse substitution", 1 + 1 / inverse, exp(y / m))
    check_equal("power base", t / (1 + t), 1 / (1 + 1 / t))
    check_equal("logarithm of power base", m * log(inverse / (1 + inverse)), -y)

    # E and U represent exp(y/m) and exp(y) independently in rational identities.
    E, U = symbols("E U", positive=True)
    tau = ((1 - 1 / U) / (E - 1) - m / U) / (m - 1)
    t_inverse = 1 / (E - 1)
    check_equal("transformed tau", (t_inverse - (t_inverse + m) / U) / (m - 1), tau)
    limit_profile = (1 - (1 + y) / U) / y
    g_small = m / y - 1 / (E - 1)
    g_large = 1 / y - 1 / (U - 1)
    check_equal(
        "strict comparison identity",
        limit_profile - tau,
        (1 - 1 / U) * (g_small - g_large) / (m - 1),
    )

    difference = exp(z / 2) - exp(-z / 2) - z
    check_equal("difference at zero", difference.subs(z, 0), 0)
    check_equal(
        "positive derivative of difference",
        diff(difference, z),
        (exp(z / 2) - 1) ** 2 / (2 * exp(z / 2)),
    )
    check_equal("exponential gap", exp(z / 2) * (difference + z), exp(z) - 1)
    g = 1 / z - 1 / (exp(z) - 1)
    gap, threshold = exp(z) - 1, z * exp(z / 2)
    check_equal(
        "negative derivative of g",
        diff(g, z) * z**2 * gap**2,
        (threshold - gap) * (threshold + gap),
    )

    check_equal(
        "convergent witness identity",
        tau,
        m / (m - 1) * ((1 - 1 / U) / y * (y / m) / (E - 1) - 1 / U),
    )


def check_limit_profile():
    y = symbols("y", positive=True)
    k = symbols("k", integer=True, nonnegative=True)
    equation = exp(y) - 1 - y - y**2
    F = (1 - (1 + y) * exp(-y)) / y
    check_equal("profile derivative", diff(F, y), -exp(-y) * equation / y**2)
    check_equal("quadratic coefficient", 1 / factorial(2) - 1, -Rational(1, 2))
    check_equal("Taylor coefficient recurrence", (k + 1) / factorial(k + 1), 1 / factorial(k))
    check_equal(
        "first strict factorial comparison",
        Rational(1, 4) - 1 / factorial(3),
        Rational(1, 12),
    )
    check_equal("geometric tail sum", Rational(1, 2) / (1 - Rational(1, 2)), 1)
    check_equal("lower bound at two", sum(S(2)**j / factorial(j) for j in range(5)), 7)
    check_equal(
        "profile at root",
        (1 - (1 + y) / (1 + y + y**2)) / y,
        y / (1 + y + y**2),
    )


if __name__ == "__main__":
    check_upper_comparison()
    check_limit_profile()
    print("[PASS] ARXM-30035 exact symbolic identities and rational constants")
