#!/usr/bin/env python3
"""Check the published source and exact four-agent split-item fixtures."""

import argparse
from fractions import Fraction
from itertools import combinations, product
import json
from urllib.request import Request, urlopen

DOI = "10.4230/LIPIcs.ISAAC.2024.12"
TITLES = {
    "Partitioning Problems with Splittings and Interval Targets",
    "Asymmetric Number Partitioning with Splitting and Interval Targets",
}
AGENTS = 4


def check_source():
    request = Request(
        f"https://api.openalex.org/works/https://doi.org/{DOI}",
        headers={"User-Agent": "UnsolvedScience-Reduction-FAIR-10048/1.0"},
    )
    with urlopen(request, timeout=20) as response:
        work = json.load(response)

    assert work["doi"].casefold() == f"https://doi.org/{DOI}".casefold()
    # OpenAlex currently presents the associated preprint's title.
    assert work["title"] in TITLES
    print(f"OpenAlex: {work['doi']} | {work['title']}")


def equal_partition(weights, max_split_items):
    """Exhaustive fixture solver. Rows store item amounts in the four bins."""
    quota = Fraction(sum(weights), AGENTS)
    items = range(len(weights))
    for split_count in range(max_split_items + 1):
        for split_items in combinations(items, split_count):
            intact_items = [item for item in items if item not in split_items]
            for bins in product(range(AGENTS), repeat=len(intact_items)):
                remaining = [quota] * AGENTS
                amounts = [[Fraction(0)] * AGENTS for _ in items]
                for item, bin_index in zip(intact_items, bins, strict=True):
                    remaining[bin_index] -= weights[item]
                    amounts[item][bin_index] = Fraction(weights[item])
                if min(remaining) < 0:
                    continue
                # Selected items can fill any residual capacities with fractions.
                for item in split_items:
                    unallocated = Fraction(weights[item])
                    for bin_index, capacity in enumerate(remaining):
                        used = min(capacity, unallocated)
                        remaining[bin_index] -= used
                        unallocated -= used
                        amounts[item][bin_index] = used
                    assert unallocated == 0
                assert not any(remaining)
                return amounts
    return None


def verify_allocation(weights, amounts, split_budget):
    shares = [
        [amount / weight for amount in row]
        for weight, row in zip(weights, amounts, strict=True)
    ]
    assert all(sum(row) == 1 and min(row) >= 0 for row in shares)
    support_sizes = [sum(share > 0 for share in row) for row in shares]
    assert sum(size > 1 for size in support_sizes) <= split_budget
    utility = [
        sum(weight * row[i] for weight, row in zip(weights, shares, strict=True))
        for i in range(AGENTS)
    ]
    assert all(value == Fraction(sum(weights), AGENTS) for value in utility)
    return sum(size - 1 for size in support_sizes)


def verify_fixtures():
    weights = (4,)
    allocation = equal_partition(weights, 1)
    assert allocation is not None
    assert verify_allocation(weights, allocation, 1) == 3
    print("One item of value 4: one split item, three extra owner incidences.")

    weights = (2,) * 6
    assert equal_partition(weights, 1) is None
    allocation = equal_partition(weights, 2)
    assert allocation is not None
    verify_allocation(weights, allocation, 2)
    print("Six items of value 2: impossible with one split item, feasible with two.")

    assert equal_partition((4, 4, 4), 2) is None
    print("Three items of value 4: quota 3 requires splitting all three.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true", help="Run exact checks only")
    args = parser.parse_args()
    if not args.offline:
        check_source()
    verify_fixtures()


if __name__ == "__main__":
    main()
