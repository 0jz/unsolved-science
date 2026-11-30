#!/usr/bin/env python3
"""Check the source DOI and reproduce two EFX verifier false positives."""

import argparse
import json
from urllib.request import Request, urlopen

DOI = "10.1016/j.artint.2023.103965"
TITLE = "Fair division of indivisible goods: Recent progress and open questions"


def check_source():
    request = Request(
        f"https://api.crossref.org/works/{DOI}",
        headers={"User-Agent": "UnsolvedScience-SpecAudit-SOC-20572/1.0"},
    )
    with urlopen(request, timeout=20) as response:
        work = json.load(response)["message"]

    assert work["DOI"].casefold() == DOI
    assert work["title"][0].casefold() == TITLE.casefold()
    assert work["published"]["date-parts"][0][0] == 2023
    print(f"Crossref: {DOI} | {work['title'][0]} | 2023")


def efx_comparisons(values, allocation, *, positive_only=False):
    """Apply the removal inequalities. Allocation coverage is a separate test."""
    for evaluator, row in enumerate(values):
        own = sum(row[item] for item in allocation[evaluator])
        for owner, bundle in enumerate(allocation):
            if owner == evaluator:
                continue
            other = sum(row[item] for item in bundle)
            for removed in bundle:
                if not positive_only or row[removed] > 0:
                    yield evaluator, owner, removed, own, other - row[removed]


def full_partition(allocation, num_goods):
    return sorted(item for bundle in allocation for item in bundle) == list(
        range(num_goods)
    )


def failures(comparisons):
    return [comparison for comparison in comparisons if comparison[3] < comparison[4]]


def verify_witnesses():
    # Goods x, y, z. The first evaluator gives z value zero, the owner gives it one.
    values = ((1, 2, 0), (1, 3, 1))
    allocation = ((0,), (1, 2))

    assert full_partition(allocation, 3)
    assert failures(efx_comparisons(values, allocation, positive_only=True)) == []
    assert failures(efx_comparisons(values, allocation)) == [(0, 1, 2, 1, 2)]
    print("Complete assignment: positive-only check passes, removing z leaves 2 > 1.")

    incomplete = ((0,), (1,))
    assert failures(efx_comparisons(values, incomplete)) == []
    assert not full_partition(incomplete, 3)
    print("Dropped z: removal checks pass, but the full-partition check fails.")

    valid = ((1,), (0, 2))
    assert full_partition(valid, 3)
    assert failures(efx_comparisons(values, valid)) == []
    print("Control assignment: the full partition and all removal checks pass.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true", help="Run exact checks only")
    args = parser.parse_args()
    if not args.offline:
        check_source()
    verify_witnesses()


if __name__ == "__main__":
    main()
