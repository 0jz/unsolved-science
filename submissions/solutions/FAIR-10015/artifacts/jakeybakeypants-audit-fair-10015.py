#!/usr/bin/env python3
"""Check the median-cut source and reproduce a signed cake counterexample."""

import argparse
from fractions import Fraction as F
import json
from urllib.parse import quote
from urllib.request import Request, urlopen

DOI = "10.1016/0166-218X(84)90005-2"
TITLE = "A note on cake cutting"
DENSITIES = (
    ((F(0), F(1, 8), F(4)), (F(1, 8), F(1, 4), F(-2)),
     (F(1, 4), F(3, 4), F(0)), (F(3, 4), F(1), F(3))),
    ((F(0), F(1, 24), F(6)), (F(1, 24), F(1, 4), F(6, 5)),
     (F(1, 4), F(3, 4), F(0)), (F(3, 4), F(1), F(2))),
    ((F(0), F(3, 4), F(2, 3)), (F(3, 4), F(1), F(2))),
    ((F(0), F(7, 8), F(4, 7)), (F(7, 8), F(1), F(4))),
)


def check_source():
    doi_path = quote(DOI, safe="/")
    request = Request(
        f"https://api.openalex.org/works/https://doi.org/{doi_path}",
        headers={"User-Agent": "UnsolvedScience-SpecAudit-FAIR-10015/1.0"},
    )
    with urlopen(request, timeout=20) as response:
        work = json.load(response)
    assert work["doi"].casefold() == f"https://doi.org/{DOI}".casefold()
    assert work["title"].casefold() == TITLE.casefold()
    print(f"OpenAlex: {work['doi']} | {work['title']}")


def value(density, a, b):
    return sum(height * max(F(0), min(b, right) - max(a, left))
               for left, right, height in density)


def leftmost_cut(density, a, b, target):
    accumulated = F(0)
    for left, right, height in density:
        start, stop = max(a, left), min(b, right)
        if start >= stop:
            continue
        if accumulated == target:
            return start
        end_value = accumulated + (stop - start) * height
        if height and min(accumulated, end_value) <= target <= max(accumulated, end_value):
            return start + (target - accumulated) / height
        accumulated = end_value
    raise ValueError("No cut attains the requested value")


def half_value_cut(density, a, b):
    return leftmost_cut(density, a, b, value(density, a, b) / 2)


def verify_witness():
    left, right = F(0), F(1)
    assert all(value(density, left, right) == 1 for density in DENSITIES)
    cuts = tuple(half_value_cut(density, left, right) for density in DENSITIES)
    assert cuts == (F(1, 8), F(1, 4), F(3, 4), F(7, 8))
    assert value(DENSITIES[0], left, F(5, 6)) == F(1, 2)

    a, b = DENSITIES[:2]
    # Both left-assigned agents' densities are zero throughout the top-level
    # admissible cut interval, so each endpoint calculation holds inside it.
    first_range = (cuts[1], cuts[2])
    for density, expected in ((a, F(1, 4)), (b, F(1, 2))):
        assert (first_range[0], first_range[1], F(0)) in density
        assert all(value(density, left, first_cut) == expected for first_cut in first_range)
    second_range = tuple(half_value_cut(density, left, first_range[0]) for density in (a, b))
    assert second_range == (F(1, 32), F(1, 24))
    # A's prefix slope is positive on the entire second interval, so the
    # highest A can receive is its value at the right endpoint.
    assert a[0] == (F(0), F(1, 8), F(4))
    assert second_range[1] <= a[0][1]
    assert value(a, left, second_range[1]) == F(1, 6) < F(1, 4)
    print("Top-level half-value marks:", ", ".join(map(str, cuts)))
    print("Every pair of median-interval cuts gives agent 0 value at most 1/6 < 1/4.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true", help="Run exact checks only")
    args = parser.parse_args()
    if not args.offline:
        check_source()
    verify_witness()


if __name__ == "__main__":
    main()
