#!/usr/bin/env python3
"""Exact flux and midpoint checks for the PHYS-20857 steady-slab controls."""

import argparse
from fractions import Fraction
import json
from urllib.request import Request, urlopen


DOI = "10.1088/0031-8949/70/2-3/007"


def check_reference():
    request = Request(
        f"https://api.crossref.org/works/{DOI}",
        headers={"User-Agent": "UnsolvedScience-PHYS-20857/1.0"},
    )
    with urlopen(request, timeout=20) as response:
        record = json.load(response)["message"]
    title = record["title"][0]
    if record["DOI"].casefold() != DOI or not title.casefold().startswith(
        "fickian diffusion equation"
    ):
        raise ValueError(f"Unexpected Crossref record for {DOI}: {title}")
    print(f"Crossref {DOI}: {title}")


def check_slab(left, right, geometric_midpoint):
    # The magnitude of the flux equals D times the concentration slope or
    # (M*RT) times the log concentration slope. Length is one and D is one.
    # Both protocols have right/left = 4. Choosing M*RT = 3/log(4) fits the
    # first protocol's flux. Each geometric half-slab has a log ratio log(2),
    # exactly half of log(4), so the log closure gives 3 on each half.
    arithmetic_midpoint = Fraction(left + right, 2)
    assert geometric_midpoint**2 == left * right
    assert Fraction(geometric_midpoint, left) == Fraction(right, geometric_midpoint) == 2
    fick_flux = 2 * (arithmetic_midpoint - left)
    assert fick_flux == 2 * (right - arithmetic_midpoint) == right - left
    log_flux = 3 * 2 * Fraction(1, 2)
    return arithmetic_midpoint, geometric_midpoint, fick_flux, log_flux


def check_counterexample():
    first = check_slab(1, 4, 2)
    scaled = check_slab(4, 16, 8)
    assert first == (Fraction(5, 2), 2, 3, 3)
    assert scaled == (10, 8, 12, 3)
    for boundaries, (arithmetic, geometric, fick, log) in (("1 to 4", first), ("4 to 16", scaled)):
        print(f"{boundaries}: midpoint {arithmetic} vs {geometric}, flux {fick} vs {log}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true", help="Run the exact checks only.")
    args = parser.parse_args()
    if not args.offline:
        check_reference()
    check_counterexample()


if __name__ == "__main__":
    main()
