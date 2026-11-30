#!/usr/bin/env python3
"""Verify reconstruction from ordered maximin-share instances."""

import argparse
from fractions import Fraction
from itertools import product
import json
from urllib.request import Request, urlopen

DOI = "10.1145/3381525"
TITLE = "Approximation Algorithms for Maximin Fair Division"


def check_source():
    request = Request(
        f"https://api.openalex.org/works/https://doi.org/{DOI}",
        headers={"User-Agent": "UnsolvedScience-Reduction-FAIR-10024/1.0"},
    )
    with urlopen(request, timeout=20) as response:
        work = json.load(response)
    assert work["doi"].casefold() == f"https://doi.org/{DOI}"
    assert work["title"].casefold() == TITLE.casefold()
    print(f"OpenAlex: {work['doi']} | {work['title']}")


def mms(row, num_agents):
    """Exhaustively compute the exact single-agent MMS for a small fixture."""
    return max(
        min(sum(value for value, owner in zip(row, orders, strict=True) if owner == i)
            for i in range(num_agents))
        for orders in product(range(num_agents), repeat=len(row))
    )


def utilities(values, owners):
    return tuple(
        sum(value for value, owner in zip(row, owners, strict=True) if owner == i)
        for i, row in enumerate(values)
    )


def reconstruct(values, rank_owners):
    """Return the owner of each original item, in the original index order."""
    remaining = set(range(len(rank_owners)))
    item_owners = [-1] * len(rank_owners)
    for agent in rank_owners:
        item = max(remaining, key=lambda i: (values[agent][i], -i))
        remaining.remove(item)
        item_owners[item] = agent
    return item_owners


def verify_fixtures():
    values = ((1, 9, 8, 2), (8, 2, 1, 9))
    ordered = tuple(tuple(sorted(row, reverse=True)) for row in values)
    assert tuple(mms(row, 2) for row in values) == tuple(mms(row, 2) for row in ordered) == (10, 10)
    for owners in product(range(2), repeat=4):
        source_utility = utilities(ordered, owners)
        original_utility = utilities(values, reconstruct(values, owners))
        assert all(new >= old for old, new in zip(source_utility, original_utility, strict=True))

    assert utilities(ordered, (0, 1, 1, 0)) == (10, 10)
    assert utilities(values, (0, 1, 1, 0)) == (3, 3)
    assert utilities(values, reconstruct(values, (0, 1, 1, 0))) == (17, 17)
    print("Same rank assignment: sorted (10,10), naive item labels (3,3), reconstruction (17,17).")

    older = Fraction(3, 4)
    improved = Fraction(10, 13)
    benchmark = ((39, 26, 26, 13),) * 2
    assert mms(benchmark[0], 2) == 52
    assert min(utilities(benchmark, (0, 1, 1, 1))) == older * 52 == 39
    assert improved * 52 == 40
    print("At MMS 52, an allocation of minimum utility 39 passes 3/4 and fails 10/13.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true", help="Run exact checks only")
    args = parser.parse_args()
    if not args.offline:
        check_source()
    verify_fixtures()


if __name__ == "__main__":
    main()
