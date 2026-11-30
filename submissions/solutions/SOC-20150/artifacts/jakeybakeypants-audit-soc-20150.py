#!/usr/bin/env python3
"""Verify a scale-selection counterexample for a two-district policy model."""

import argparse
import json
from urllib.request import Request, urlopen

DOI = "10.18174/sesmo.2020a16226"
TITLE = "Eight grand challenges in socio-environmental systems modeling"
THRESHOLD = 4
POLICIES = {"target_first": (2, 0), "uniform": (1, 1)}


def check_source():
    request = Request(
        f"https://api.openalex.org/works/https://doi.org/{DOI}",
        headers={"User-Agent": "UnsolvedScience-SpecAudit-SOC-20150/1.0"},
    )
    with urlopen(request, timeout=20) as response:
        work = json.load(response)

    assert work["doi"].casefold() == f"https://doi.org/{DOI}"
    assert work["title"].casefold() == TITLE.casefold()
    print(f"OpenAlex: {work['doi']} | {work['title']}")


def aggregate(loads):
    burden = sum(max(load - THRESHOLD, 0) for load in loads)
    return sum(loads), burden


def after_policy(loads, reductions):
    remaining = tuple(load - reduction for load, reduction in zip(loads, reductions, strict=True))
    assert min(remaining) >= 0
    return aggregate(remaining)


def verify_witness():
    first_hot = (6, 2)
    second_hot = (2, 6)
    assert aggregate(first_hot) == aggregate(second_hot) == (8, 2)
    assert all(sum(reductions) == 2 for reductions in POLICIES.values())

    first = {name: after_policy(first_hot, cut) for name, cut in POLICIES.items()}
    second = {name: after_policy(second_hot, cut) for name, cut in POLICIES.items()}
    assert first == {"target_first": (6, 0), "uniform": (6, 1)}
    assert second == {"target_first": (6, 2), "uniform": (6, 1)}
    assert first["target_first"][1] < first["uniform"][1]
    assert second["uniform"][1] < second["target_first"][1]

    print("Both baseline states: total load 8, threshold-exceedance burden 2.")
    print("All policies lower total load to 6.")
    print("Targeted vs uniform residual burden: 0 vs 1, or 2 vs 1.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true", help="Run exact checks only")
    args = parser.parse_args()
    if not args.offline:
        check_source()
    verify_witness()


if __name__ == "__main__":
    main()
