#!/usr/bin/env python3
"""Check the finite-difference certificate with integer arithmetic.

A triple (i, j, k) encodes i + j*b + k*c, with b = 1 + t,
c = 1 + t*t, and t the base-2 Liouville number. These coordinates
are unique by the transcendence argument in SOLUTION.md.
"""
from collections import Counter
from itertools import product

SHIFTS = tuple(product((0, 1), repeat=3))


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def shifted_coefficients(width, reflected):
    """Expand the coefficients of g(x - q) from one truncated cone."""
    coefficients = Counter()
    for center in product(range(width), repeat=3):
        if reflected:
            center = tuple(-coordinate - 1 for coordinate in center)
        for shift in SHIFTS:
            point = tuple(a + s for a, s in zip(center, shift, strict=True))
            coefficients[point] += (-1) ** sum(shift)
    return {point: value for point, value in coefficients.items() if value}


def expected_boundary(width, reflected):
    """Record the boundary term in each successive one-dimensional sum."""
    result = {}
    for selected in SHIFTS:
        point = tuple((-width if reflected else width) * s for s in selected)
        sign = (-1) ** (sum(selected) + (3 if reflected else 0))
        result[point] = sign
    return result


def main():
    for width in (1, 2, 3, 5, 8, 13):
        positive = shifted_coefficients(width, reflected=False)
        negative = shifted_coefficients(width, reflected=True)
        check(positive == expected_boundary(width, False), f"forward box {width}")
        check(negative == expected_boundary(width, True), f"reflected box {width}")
        check(positive[(0, 0, 0)] + negative[(0, 0, 0)] == 0, f"origin {width}")
        check(set(positive) & set(negative) == {(0, 0, 0)}, f"boundary overlap {width}")
    print("PASS: exact signed coefficients on both cones at 6 truncation widths")
    print("PASS: all interior coefficients vanish and the origin coefficients cancel")
    check(sum((-1) ** sum(shift) for shift in SHIFTS if sum(shift) == 0) == 1,
          "tile value at the origin")
    print("PASS: f(0) = 1 because every nonzero shift is at least 1")


if __name__ == "__main__":
    main()
