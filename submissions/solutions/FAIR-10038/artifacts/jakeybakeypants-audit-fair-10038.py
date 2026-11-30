#!/usr/bin/env python3
"""Verify the distinctions between PROP1, PROPX, PO, and fractional PO."""

import argparse
from fractions import Fraction
from itertools import product
import json
from urllib.request import Request, urlopen

DOI = "10.1016/j.orl.2020.07.005"
TITLE = "A polynomial-time algorithm for computing a Pareto optimal and almost proportional allocation"


def check_source():
    request = Request(
        f"https://api.openalex.org/works/https://doi.org/{DOI}",
        headers={"User-Agent": "UnsolvedScience-SpecAudit-FAIR-10038/1.0"},
    )
    with urlopen(request, timeout=20) as response:
        work = json.load(response)
    assert work["doi"].casefold() == f"https://doi.org/{DOI}"
    assert work["title"].casefold() == TITLE.casefold()
    print(f"OpenAlex: {work['doi']} | {work['title']}")


def costs_of(costs, owners):
    return tuple(
        sum(cost for cost, owner in zip(row, owners, strict=True) if owner == agent)
        for agent, row in enumerate(costs)
    )


def dominates(other, baseline):
    pairs = tuple(zip(other, baseline, strict=True))
    return all(x <= y for x, y in pairs) and any(x < y for x, y in pairs)


def is_pareto_optimal(costs, owners):
    baseline = costs_of(costs, owners)
    return not any(
        dominates(costs_of(costs, other), baseline)
        for other in product(range(len(costs)), repeat=len(owners))
    )


def proportional_status(costs, owners):
    prop1, propx = True, True
    for agent, row in enumerate(costs):
        bundle = [cost for cost, owner in zip(row, owners, strict=True) if owner == agent]
        load = sum(bundle)
        threshold = Fraction(sum(row), len(costs))
        if load > threshold:
            passes = [load - item <= threshold for item in bundle]
            prop1 &= any(passes)
            propx &= all(passes)
    return prop1, propx


def verify_witnesses():
    costs = ((1, 6, 3), (1, 6, 3))
    owners = (0, 0, 1)
    assert is_pareto_optimal(costs, owners)
    assert proportional_status(costs, owners) == (True, False)
    print("Costs (1,6,3): integral PO and PROP1 hold, but PROPX fails.")

    costs = ((3, 1), (4, 2))
    owners = (0, 1)
    assert is_pareto_optimal(costs, owners)
    assert proportional_status(costs, owners) == (True, True)
    fractional_shares = ((Fraction(1, 2), 1), (Fraction(1, 2), 0))
    assert all(sum(column) == 1 for column in zip(*fractional_shares, strict=True))
    fractional_costs = tuple(
        sum(cost * share for cost, share in zip(row, shares, strict=True))
        for row, shares in zip(costs, fractional_shares, strict=True)
    )
    assert fractional_costs == (Fraction(5, 2), 2)
    assert dominates(fractional_costs, costs_of(costs, owners))
    print("Cost pair (3,2) is integral PO but fractionally dominated by (5/2,2).")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true", help="Run exact checks only")
    args = parser.parse_args()
    if not args.offline:
        check_source()
    verify_witnesses()


if __name__ == "__main__":
    main()
