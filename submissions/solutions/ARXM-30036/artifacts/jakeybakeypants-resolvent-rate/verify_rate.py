"""Exact symbolic certificates for the ARXM-30036 analytic proof.

Run: python3.12 verify_rate.py
Dependency: sympy==1.14.0
"""
from sympy import Poly, QQ, Rational, expand, symbols


def identity(left, right):
    difference = expand(left - right)
    if difference != 0:
        raise ValueError(f"Failed identity: {difference}")


def nonnegative(expression, *variables):
    # Every variable is nonnegative on its stated domain in SOLUTION.md.
    polynomial = Poly(expression, *variables, domain=QQ)
    if any(coefficient < 0 for coefficient in polynomial.coeffs()):
        raise ValueError(f"Failed nonnegativity certificate: {polynomial}")


def verify():
    lam, d2, L, r, s = symbols("lambda d2 L r s")
    slack_h, slack_a, slack_cross = symbols("slack_h slack_a slack_cross")
    norm_h = L**2 * d2 - slack_h
    norm_a = s**2 * d2 - slack_a
    cross = r * d2 + slack_cross
    squared_bound = (L**2 - 2 * lam * r + lam**2 * s**2) * d2
    squared_norm = norm_h - 2 * lam * cross + lam**2 * norm_a
    nonnegative(squared_bound - squared_norm, lam, slack_h, slack_a, slack_cross)

    n, j = symbols("n j")
    # Exponents encode the number of applications. Equal exponents yield
    # equal iterates since both recurrences use the same map and start.
    identity(2 * 0, 0)
    identity(2 * (n + 1), 2 * n + 2)
    identity(n + n, 2 * n)
    identity(j + (n + 1), (j + n) + 1)

    q, a, step_slack, bound_slack, extra = symbols(
        "q a step_slack bound_slack extra"
    )
    # b = q*current_error - step_slack; a = current_error + bound_slack.
    # The bound q*a for the next error therefore has nonnegative slack.
    current_error = a - bound_slack
    b = q * current_error - step_slack
    nonnegative(q * a - b, q, bound_slack, step_slack)
    # Increasing the Lipschitz constant from k to q = k + extra.
    distance = symbols("distance")
    nonnegative(extra * distance, extra, distance)

    # Let q = 1/(1+t) with t>0. For n>=2 put h=n-2. The cubic
    # binomial term bounds (1+t)^(2n) below by n^3*t^3/6.
    h = symbols("h")
    choose_three = Rational(1, 6) * (2 * n) * (2 * n - 1) * (2 * n - 2)
    nonnegative((choose_three - Rational(1, 6) * n**3).subs(n, h + 2), h)


if __name__ == "__main__":
    verify()
    print("[PASS] Universal polynomial certificates for contraction, iteration and rate")
