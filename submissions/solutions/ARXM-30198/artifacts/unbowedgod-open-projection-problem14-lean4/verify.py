#!/usr/bin/env python3
"""Exact algebraic certificates for the cap sweep in Problem 14.

All comparisons use Fraction. Polynomial equalities are coefficientwise,
so they apply to the entire stated parameter intervals. SOLUTION.md
supplies the topology and the geometric interpretation of the certificates.
"""
from fractions import Fraction as Q


OFFSET = Q(1, 4)


class Polynomial:
    """Sparse multivariate polynomials with rational coefficients."""

    def __init__(self, value=0):
        terms = value if isinstance(value, dict) else {(): Q(value)}
        self.terms = {monomial: coeff for monomial, coeff in terms.items() if coeff}

    def __add__(self, other):
        other = as_poly(other)
        terms = self.terms.copy()
        for monomial, coeff in other.terms.items():
            terms[monomial] = terms.get(monomial, Q(0)) + coeff
        return Polynomial(terms)

    __radd__ = __add__

    def __neg__(self):
        return Polynomial({monomial: -coeff for monomial, coeff in self.terms.items()})

    def __sub__(self, other):
        return self + (-as_poly(other))

    def __rsub__(self, other):
        return as_poly(other) + (-self)

    def __mul__(self, other):
        other = as_poly(other)
        terms = {}
        for left, a in self.terms.items():
            for right, b in other.terms.items():
                monomial = tuple(sorted(left + right))
                terms[monomial] = terms.get(monomial, Q(0)) + a * b
        return Polynomial(terms)

    __rmul__ = __mul__

    def __pow__(self, exponent):
        result = Polynomial(1)
        for _ in range(exponent):
            result *= self
        return result


def as_poly(value):
    return value if isinstance(value, Polynomial) else Polynomial(value)


def variables(names):
    return [Polynomial({(name,): Q(1)}) for name in names.split()]


def equal(left, right):
    difference = as_poly(left) - right
    if difference.terms:
        raise ValueError(f"Polynomial identity failed: {difference.terms}")


def check(condition, label):
    if not condition:
        raise ValueError(f"Failed: {label}")


def radius(t):
    return (1 - t) * (t + OFFSET)


def lower(t):
    return t - radius(t)


def upper(t):
    return t + radius(t)


def select_radius_offset():
    """Search dyadic offsets with small caps and overlap near the south pole."""
    for numerator in range(1, 16):
        offset = Q(numerator, 16)
        maximum_radius = (1 + offset) ** 2 / 4
        first_south_pole_hit = 1 - offset
        if maximum_radius < Q(1, 2) and first_south_pole_hit <= Q(3, 4):
            return offset
    raise ValueError("No suitable radius offset")


def verify_radial():
    offset = select_radius_offset()
    check(offset == OFFSET, "search recovers the construction offset")
    print(f"PASS: exact parameter search selected offset {offset}")
    t, a, b, u = variables("t a b u")
    # Nonnegative factors on [0,1] and an upper bound by a completed square.
    equal(radius(t), Q(25, 64) - (t - Q(3, 8)) ** 2)
    check(0 < radius(Q(0)) < Q(25, 64) < 1, "cap radii below pi")
    check(Q(1, 4) > 0, "second radius factor is positive on [0,1]")
    equal(radius(1), 0)
    # Lower strict monotonicity for 0 <= a < b <= 1. Upper strict
    # monotonicity for 0 <= a < b <= 7/8, since a+b < 7/4.
    equal(lower(b) - lower(a), (b - a) * (b + a + Q(1, 4)))
    equal(upper(b) - upper(a), (b - a) * (Q(7, 4) - b - a))
    equal(Q(7, 4) - a - b, 2 * (Q(7, 8) - b) + (b - a))
    equal(upper(t) - 1, (1 - t) * (t - Q(3, 4)))
    equal(upper(t) - lower(t), 2 * radius(t))
    check(lower(Q(0)) < 0 and lower(Q(1)) == upper(Q(1)) == 1, "endpoint caps")
    check(0 < Q(3, 4) < Q(7, 8) < 1 and upper(Q(3, 4)) == 1, "thresholds")
    # Square the scale factor. Denominators 1+t and 1-t^2 are positive
    # for 0 <= t < 1. The factorization extends continuously at t=1.
    equal(1 - t ** 2, (1 + t) * (1 - t))
    equal((t + Q(1, 4)) ** 2 * (1 - t) * (1 - t ** 2),
          (1 + t) * radius(t) ** 2)
    # Strip inequalities are the two absolute-value inequalities.
    equal(u - lower(t), radius(t) + (u - t))
    equal(upper(t) - u, radius(t) - (u - t))
    print("PASS: exact radius, scale, strip, and endpoint inequalities")


def verify_plane_geometry():
    c, s, x, y, u, v, a, b, e, d = variables("c s x y u v a b e d")
    # Rotation in the plane of the north axis and the radial unit vector.
    rx, ry = c*x + s*y, c*y - s*x
    equal(rx ** 2 + ry ** 2, (c ** 2 + s ** 2) * (x ** 2 + y ** 2))
    equal(c*rx - s*ry, (c ** 2 + s ** 2) * x)
    equal(c*ry + s*rx, (c ** 2 + s ** 2) * y)
    equal((rx-x) ** 2 + (ry-y) ** 2,
          ((c-1) ** 2 + s ** 2) * (x ** 2 + y ** 2))
    # Norm of E and the two orthogonal dot coordinates of the azimuth.
    equal((s*x)**2 + (s*y)**2 + c**2 - 1,
          s**2 * (x**2 + y**2 - 1) + (c**2 + s**2 - 1))
    equal((x*u+y*v)**2 + (-y*u+x*v)**2, (x**2+y**2)*(u**2+v**2))
    # Rational rotation of an azimuth. For unit azimuths the quantities
    # a and b are the above two dot coordinates, so a^2+b^2 = 1.
    # In particular a <= 1 and if b = 0 and a != 1, then a = -1.
    equal((1-e**2)**2 + (2*e)**2, (1+e**2)**2)
    equal((1-e**2)*a + 2*e*b - (1+e**2)*a, 2*e*(b-e*a))
    equal(a**2 - 1, (a-1)*(a+1))
    # If b != 0 use e = d*b for 0 < d < 1. The dot gain is
    # positive since 1-d*a = (1-d) + d*(1-a) > 0.
    equal(2*(d*b)*(b-(d*b)*a), 2*d*b**2*(1-d*a))
    equal(1-d*a, (1-d) + d*(1-a))
    # If b = 0 and a = -1, choose e = d, giving a strict gain too.
    equal(2*d*(0-d*(-1)), 2*d**2)
    print("PASS: exact sphere, rotation, and local azimuth identities")

if __name__ == "__main__":
    verify_radial()
    verify_plane_geometry()
