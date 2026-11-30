#!/usr/bin/env python3
"""Check the UP24 Conjecture 7.1 witness using rational arithmetic only."""

from fractions import Fraction
from itertools import pairwise, zip_longest
from math import comb

Q = Fraction
P = tuple(map(Q, (-3354, 0, 90863, 0, -325600, 0, 254375)))
BASE = QUADRATIC = Q(3354)
SLOPE = Q(15960)
KNOT = Q(2, 5)
MINIMUM = Q(4, 5)


def add(p, q, sign=1):
    return tuple(a + sign * b for a, b in zip_longest(p, q, fillvalue=Q(0)))


def scale(factor, p):
    return tuple(factor * coefficient for coefficient in p)


def evaluate(p, x):
    value = Q(0)
    for coefficient in reversed(p):
        value = coefficient + x * value
    return value


def divide_at_root(p, root):
    """Divide by x - root and check that the remainder is zero."""
    quotient = [Q(0)] * (len(p) - 1)
    quotient[-1] = p[-1]
    for k in range(len(quotient) - 1, 0, -1):
        quotient[k - 1] = p[k] + root * quotient[k]
    if p[0] + root * quotient[0] != 0:
        raise ValueError(f"Nonzero remainder at root {root}")
    return tuple(quotient)


def bernstein(p, lo, hi):
    """Express p(lo + (hi - lo) * t) in the Bernstein basis on [0, 1]."""
    degree = len(p) - 1
    monomials = [
        (hi - lo) ** k * sum(p[j] * comb(j, k) * lo ** (j - k)
                              for j in range(k, degree + 1))
        for k in range(degree + 1)
    ]
    return [
        sum(monomials[k] * Q(comb(i, k), comb(degree, k)) for k in range(i + 1))
        for i in range(degree + 1)
    ]


def bound(label, p, lo, hi, factors):
    for root, sign in factors:
        if (sign == 1 and root > lo) or (sign == -1 and root < hi):
            raise ValueError(f"Factor changes sign on the interval for {label}")
        p = scale(sign, divide_at_root(p, root))
    minimum = min(bernstein(p, lo, hi))
    if minimum < 0:
        raise ValueError(f"Negative Bernstein coefficient for {label}")
    print(f"{label} on [{lo}, {hi}]: minimum residual Bernstein coefficient {minimum}")


def majorant(x):
    return BASE + QUADRATIC * x**2 + SLOPE * max(Q(0), abs(x) - KNOT)


def expansion(p):
    chebyshev = [(Q(1),), (Q(0), Q(1))]
    while len(chebyshev) < len(p):
        chebyshev.append(add((Q(0),) + scale(2, chebyshev[-1]), chebyshev[-2], -1))
    remaining = p
    coefficients = [Q(0)] * len(p)
    for n in reversed(range(len(p))):
        coefficients[n] = remaining[n] / chebyshev[n][n]
        remaining = add(remaining, scale(coefficients[n], chebyshev[n]), -1)
    if any(remaining):
        raise ValueError("Chebyshev expansion left a nonzero remainder")
    return coefficients


def main():
    if BASE <= 0 or QUADRATIC <= 0 or SLOPE < 0 or any(P[1::2]):
        raise ValueError("Positivity, strict convexity, or evenness check failed")
    if len(P) != 7 or P[-1] <= 0:
        raise ValueError("The witness must have degree six and positive leading coefficient")

    zero, one = Q(0), Q(1)
    small = (BASE, zero, QUADRATIC)
    large = (BASE - SLOPE * KNOT, SLOPE, QUADRATIC)
    bound("μ - P", add(small, P, -1), zero, KNOT, ((KNOT, -1), (-KNOT, 1)))
    bound("μ + P", add(small, P), zero, KNOT, ((zero, 1), (zero, 1)))
    bound("μ - P", add(large, P, -1), KNOT, one, ((one, -1), (KNOT, 1)))
    # Divide the double contact globally, then use its squared factor on the whole interval.
    residual = divide_at_root(divide_at_root(add(large, P), MINIMUM), MINIMUM)
    bound("μ + P", residual, KNOT, one, ())

    nodes = (one, MINIMUM, KNOT, zero, -KNOT, -MINIMUM, -one)
    if any(not -one <= x <= one for x in nodes) or any(a <= b for a, b in pairwise(nodes)):
        raise ValueError("The alternation nodes are not strictly decreasing in [-1, 1]")
    values = [evaluate(P, x) for x in nodes]
    if any(value != (-1)**i * majorant(x) for i, (x, value) in enumerate(zip(nodes, values))):
        raise ValueError("An exact alternation contact failed")

    coefficients = expansion(P)
    if coefficients[0] != Q(-8485, 16):
        raise ValueError("The expected negative constant Chebyshev coefficient is missing")
    print(f"Alternation values: {', '.join(map(str, values))}")
    print(f"Chebyshev coefficients T_0 through T_6: {', '.join(map(str, coefficients))}")
    print("PASS: a strictly convex even majorant refutes UP24 Conjecture 7.1")


if __name__ == "__main__":
    main()
