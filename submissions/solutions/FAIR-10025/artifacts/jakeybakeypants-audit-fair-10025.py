#!/usr/bin/env python3
"""Check the primary chore-MMS sources and compare thresholds exactly."""

import argparse
from fractions import Fraction
from itertools import product
import json
from urllib.request import Request, urlopen

SOURCES = (
    ("10.1145/3465456.3467555",
     "An algorithmic framework for approximating maximin share allocation of chores"),
    ("10.1145/3580507.3597676", "A reduction from chores allocation to job scheduling"),
    ("10.1609/aaai.v39i13.33518", "Improved maximin share approximations for chores by bin packing"),
)


def check_sources():
    for doi, title in SOURCES:
        request = Request(
            f"https://api.crossref.org/works/{doi}",
            headers={"User-Agent": "UnsolvedScience-SpecAudit-FAIR-10025/1.0"},
        )
        with urlopen(request, timeout=20) as response:
            work = json.load(response)["message"]
        assert work["DOI"].casefold() == doi
        assert work["title"][0].casefold() == title.casefold()
        print(f"Crossref: {doi} | {work['title'][0]}")


def loads(costs, assignment, num_bundles):
    totals = [0] * num_bundles
    for cost, bundle in zip(costs, assignment, strict=True):
        totals[bundle] += cost
    return totals


def mms(costs, num_bundles):
    return min(
        max(loads(costs, assignment, num_bundles))
        for assignment in product(range(num_bundles), repeat=len(costs))
    )


def verify_witnesses():
    older_cost_factor = Fraction(11, 9)
    stronger_cost_factor = Fraction(13, 11)

    costs = (1, 2, 3, 3)
    beta = mms(costs, 2)
    assert beta == 5
    assert loads(costs, (0, 1, 0, 1), 2) == [4, 5]
    assert all(
        max(loads(costs, assignment, 2)) > Fraction(9, 11) * beta
        for assignment in product(range(2), repeat=len(costs))
    )
    print("Two agents: exact MMS is 5, but the 9/11 cost factor rejects every allocation.")

    claimed_loads = loads(costs, (1, 1, 0, 0), 2)
    assert claimed_loads == [6, 3]
    assert stronger_cost_factor * beta < max(claimed_loads) <= older_cost_factor * beta
    print("Loads (6, 3) pass the 11/9 cost threshold and fail the 13/11 threshold.")

    costs = (1,) * 9
    n = 3
    d = 9 * n // 11
    assert d == 2
    assert mms(costs, n) == 3 and mms(costs, d) == 5
    ordinal_loads = loads(costs, (0,) * 4 + (1,) * 3 + (2,) * 2, n)
    assert older_cost_factor * mms(costs, n) < max(ordinal_loads) <= mms(costs, d)
    print("Loads (4, 3, 2) pass the 1-of-2 ordinal threshold and fail 11/9 cardinal MMS.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true", help="Run exact checks only")
    args = parser.parse_args()
    if not args.offline:
        check_sources()
    verify_witnesses()


if __name__ == "__main__":
    main()
