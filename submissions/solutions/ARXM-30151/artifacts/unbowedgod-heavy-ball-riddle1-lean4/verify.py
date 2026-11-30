#!/usr/bin/env python3
"""Exact certificates for the scalar heavy-ball dichotomy. Standard library only."""

import argparse
from fractions import Fraction as Q
from itertools import combinations, permutations
from math import ceil, floor, isqrt


def require(condition, explanation):
    if not condition:
        raise ArithmeticError(explanation)


def square_root_bounds(interval, scale):
    lower, upper = interval
    lower = max(Q(0), lower)
    require(0 <= upper and lower <= upper, "inconsistent square-root interval")
    lo = isqrt((lower.numerator * scale**2) // lower.denominator)
    hi = isqrt((upper.numerator * scale**2) // upper.denominator)
    return Q(lo, scale), Q(hi + 1, scale)


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def scale_interval(c, interval):
    x, y = (c * endpoint for endpoint in interval)
    return min(x, y), max(x, y)


def mul(a, b):
    candidates = [x * y for x in a for y in b]
    return min(candidates), max(candidates)


class DyadicAngles:
    """Sparse rational polynomials in z = exp(i*pi/(2*K)), with z^(2*K) = -1."""

    def __init__(self, period):
        require(period >= 4 and period & (period - 1) == 0, "expected a dyadic period")
        self.k = period
        self.degree = 2 * period
        self._cos_table = None
        self._bits = 64

    def polynomial(self, terms):
        result = {}
        for power, coefficient in terms:
            power %= 2 * self.degree
            if power >= self.degree:
                power -= self.degree
                coefficient = -coefficient
            result[power] = result.get(power, Q(0)) + coefficient
        return {power: value for power, value in result.items() if value}

    def linear(self, *summands):
        return self.polynomial(
            (power, scalar * value)
            for scalar, polynomial in summands
            for power, value in polynomial.items()
        )

    def multiply(self, a, b):
        return self.polynomial(
            (i + j, x * y) for i, x in a.items() for j, y in b.items()
        )

    def cos(self, n):
        return self.polynomial([(n, Q(1, 2)), (-n, Q(1, 2))])

    def sin(self, n):
        return self.polynomial([(n - self.k, Q(1, 2)), (-n - self.k, Q(-1, 2))])

    def cosine_table(self):
        scale = 1 << self._bits
        cos = Q(0), Q(0)  # cos(pi/2)
        for _ in range(self.k.bit_length() - 1):
            cos = square_root_bounds(scale_interval(Q(1, 2), add((Q(1), Q(1)), cos)), scale)
        sin = square_root_bounds(add((Q(1), Q(1)), scale_interval(-1, mul(cos, cos))), scale)

        def outward(interval):
            lo, hi = interval
            return Q(floor(lo * scale), scale), Q(ceil(hi * scale), scale)

        real, imag = (Q(1), Q(1)), (Q(0), Q(0))
        result = []
        for _ in range(self.degree):
            result.append(real)
            real, imag = (
                outward(add(mul(real, cos), scale_interval(-1, mul(imag, sin)))),
                outward(add(mul(real, sin), mul(imag, cos))),
            )
        return result

    def sign(self, polynomial):
        if not polynomial:
            return 0
        # A nonzero reduced polynomial cannot vanish: x^(2*K)+1 is
        # irreducible by Eisenstein at 2 after substituting x+1.
        require(
            polynomial == self.polynomial((-i, c) for i, c in polynomial.items()),
            "sign test requires a real algebraic number",
        )
        while True:
            if self._cos_table is None:
                self._cos_table = self.cosine_table()
            interval = Q(0), Q(0)
            for power, value in polynomial.items():
                interval = add(interval, scale_interval(value, self._cos_table[power]))
            if interval[0] > 0:
                return 1
            if interval[1] < 0:
                return -1
            self._bits *= 2
            self._cos_table = None


def check_projected_cycle(mu, L, gamma, beta):
    H = gamma * L
    require(gamma > 0 and -1 < beta < 1 and H < 2 * (1 + beta), "quadratic stability")
    require(H >= 64 * (1 - beta) and mu <= L / 16, "cycle branch hypotheses")
    K = 4
    while True:
        field = DyadicAngles(K)
        one = field.cos(0)
        a = field.linear((1 + beta, one), (-(1 + beta), field.cos(4)))
        if field.sign(field.linear((1, a), (-H / 2, one))) <= 0:
            break
        K *= 2
    require(field.sign(field.linear((1, a), (-H / 8, one))) > 0, "dyadic lower bound")
    require(
        field.sign(field.linear((1, a), (-4 * (1 - beta) - gamma * mu, one))) >= 0,
        "universal lower secant margin",
    )
    require(
        field.sign(field.linear((-1, a), (H - 4 * (1 - beta), one))) >= 0,
        "universal upper secant margin",
    )

    positions = [field.cos(4 * t + 1) for t in range(K)]
    gradients = [
        field.linear(
            (1 / gamma, field.multiply(a, x)),
            ((1 - beta) / gamma, field.multiply(field.sin(4), field.sin(4 * t + 1))),
        )
        for t, x in enumerate(positions)
    ]
    for t, x in enumerate(positions):
        require(field.cos(4 * (t + K) + 1) == x, f"periodicity at {t}")
        update = field.linear((1 + beta, x), (-gamma, gradients[t]), (-beta, positions[t - 1]))
        require(update == positions[(t + 1) % K], f"exact heavy-ball update at {t}")

    # Every pair of samples satisfies the sector bounds. The max-of-cones
    # construction in the proof then gives a global gradient in the same sector,
    # including both exterior tails. The primitive is C^1.
    for i, j in combinations(range(K), 2):
        dx = field.linear((1, positions[j]), (-1, positions[i]))
        dg = field.linear((1, gradients[j]), (-1, gradients[i]))
        order = field.sign(dx)
        require(order != 0, f"distinct orbit points at {i}, {j}")
        lower = field.linear((order, dg), (-mu * order, dx))
        upper = field.linear((L * order, dx), (-order, dg))
        require(field.sign(lower) >= 0 and field.sign(upper) >= 0, f"sector at {i}, {j}")
    return f"exact period {K}: {K} updates and {K * (K - 1) // 2} secant pairs"


def verify(mu, L, gamma, beta):
    require(0 < mu <= L / 512, "require 0 < mu/L <= 1/512")
    q = mu / L
    R = 1 - 256 * q

    def product(curvature, radius):
        require(mu <= curvature <= L and radius >= R >= 0, "quadratic admissibility or radius")
        require(radius**2 <= abs(beta), "Vieta product bound")

    def sign(curvature, x):
        require(mu <= curvature <= L and abs(x) >= R, "quadratic admissibility or radius")
        p = x**2 - (1 + beta - gamma * curvature) * x + beta
        require(p <= 0, "quadratic sign bound")
        return f"quadratic: p({x})={p} <= 0, root modulus >= {abs(x)}"

    if abs(beta) >= 1:
        product(mu, Q(1))
        return "quadratic: Vieta product gives root modulus >= 1"
    if gamma <= 0:
        return sign(mu, Q(1))
    if gamma * L >= 2 * (1 + beta):
        return sign(L, Q(-1))
    if gamma * L <= 64 * (1 - beta):
        if 1 - beta <= 256 * q:
            product(mu, R)
            return f"quadratic: Vieta product gives root modulus >= {R}"
        return sign(mu, 1 - 128 * q)
    return check_projected_cycle(mu, L, gamma, beta)


def search_rational_cycles():
    """Explore small integer orbits and check their exact rational interpolants."""
    mu, L, gamma, beta = Q(1, 512), Q(1), Q(3), Q(31, 32)
    for k in (3, 4):
        for x in permutations(range(-2, 3), k):
            if x[0] != min(x):
                continue
            g = [((1 + beta) * x[t] - x[(t + 1) % k] - beta * x[t - 1]) / gamma
                 for t in range(k)]
            knots = sorted(zip(x, g))
            slopes = [(v - u) / (b - a) for (a, u), (b, v) in zip(knots, knots[1:])]
            if all(mu <= slope <= L for slope in slopes):
                require(
                    all(x[(t + 1) % k] == x[t] - gamma * g[t] + beta * (x[t] - x[t - 1])
                        for t in range(k)),
                    "rational witness updates",
                )
                # Cross-check the derivative of the explicit objective in the proof.
                a, b, c = Q(-1, 96), Q(31, 32), Q(1, 32)
                explicit_gradient = [a + b * (p + 1) + c * max(0, p + 1) for p in x]
                require(explicit_gradient == g, "explicit potential gradient data")
                require(mu <= min(b, b + c) <= max(b, b + c) <= L, "explicit potential tails")
                return (
                    f"integer orbit {x}, sorted gradients {[str(v) for _, v in knots]}, "
                    f"slopes {[str(s) for s in slopes]}"
                )
    raise ArithmeticError("integer cycle search found no witness")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mu", type=Q)
    parser.add_argument("--L", type=Q)
    parser.add_argument("--gamma", type=Q)
    parser.add_argument("--beta", type=Q)
    args = parser.parse_args()
    values = args.mu, args.L, args.gamma, args.beta
    if any(v is not None for v in values):
        if any(v is None for v in values):
            parser.error("supply --mu, --L, --gamma and --beta together")
        print("PASS", verify(*values))
        return
    q = Q(1, 512)
    examples = [
        ("unstable-product", q, Q(1), Q(1), Q(-1)),
        ("nonpositive-step", q, Q(1), Q(0), Q(1, 2)),
        ("quadratic-boundary", q, Q(1), Q(3), Q(1, 2)),
        ("slow-small-step", q, Q(1), Q(1, 4), Q(-1, 2)),
        ("slow-product", q, Q(1), Q(1, 4), Q(3, 4)),
        ("periodic-large-step", q, Q(1), Q(3), Q(31, 32)),
        ("periodic-finer", q, Q(1), Q(1, 8), Q(1023, 1024)),
        ("periodic-scaled", q, Q(3), Q(1, 96), Q(8191, 8192)),
    ]
    for name, *data in examples:
        print(f"PASS {name}: {verify(*data)}")
    print("PASS rational search:", search_rational_cycles())


if __name__ == "__main__":
    main()
