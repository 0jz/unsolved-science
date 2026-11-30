#!/usr/bin/env python3
"""Construct a cubic with an unstable gain interval missed by a fixed grid."""

import argparse
from fractions import Fraction
import json
from urllib.request import Request, urlopen


DOI_URL = "https://doi.org/10.1134/s106423071104006x"


def check_reference():
    request = Request(
        f"https://api.openalex.org/works/{DOI_URL}",
        headers={"User-Agent": "UnsolvedScience-PHYS-21474/1.0"},
    )
    with urlopen(request, timeout=20) as response:
        record = json.load(response)
    title = record["title"]
    if record["doi"].casefold() != DOI_URL or not title.casefold().startswith(
        "algorithms for finding hidden oscillations in nonlinear systems"
    ):
        raise ValueError(f"Unexpected OpenAlex record: {title}")
    print(f"OpenAlex {DOI_URL}: {title}")


def coefficients(gain, center, half_width):
    """Return a,b,c in s**3+a*s**2+b*s+c for a rank-one affine family."""
    linear = 2 + gain
    constant = 4 - center**2 + half_width**2 + (4 + 2 * center) * gain
    return linear, linear, constant


def routh_column(gain, center, half_width):
    a, b, c = coefficients(gain, center, half_width)
    margin = a * b - c
    assert a > 0 and b > 0 and c > 0
    assert margin == (gain - center) ** 2 - half_width**2
    return 1, a, margin / a, c


def check_grid(grid):
    points = sorted({Fraction(0), Fraction(1), *grid})
    assert points[0] == 0 and points[-1] == 1
    left, right = max(zip(points, points[1:]), key=lambda pair: pair[1] - pair[0])
    center = (left + right) / 2
    half_width = (right - left) / 4
    assert all(left < c < right for c in (center - half_width, center + half_width))

    # All samples lie outside the unstable interval, where every entry of
    # the cubic Routh column is positive. At its center the signs +,+,-,+
    # give two right-half-plane roots even though all coefficients are positive.
    for gain in points:
        assert all(entry > 0 for entry in routh_column(gain, center, half_width))
    at_center = routh_column(center, center, half_width)
    assert tuple(entry > 0 for entry in at_center) == (True, True, False, True)
    # At either boundary the polynomial factors as (s+a)(s^2+a).
    for gain in (center - half_width, center + half_width):
        a, b, c = coefficients(gain, center, half_width)
        assert a == b and c == a * b
    print(f"{len(points)} stable sample gains. Missed interval "
          f"({center - half_width}, {center + half_width}) has two unstable modes.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true", help="Run the exact checks only.")
    args = parser.parse_args()
    if not args.offline:
        check_reference()
    check_grid((Fraction(0), Fraction(1)))
    check_grid(Fraction(i, 100) for i in range(101))


if __name__ == "__main__":
    main()
