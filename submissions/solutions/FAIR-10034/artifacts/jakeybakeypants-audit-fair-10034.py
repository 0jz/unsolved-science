#!/usr/bin/env python3
"""Check the existence-theorem citation and exact path-order regression fixture."""

import argparse
from itertools import combinations_with_replacement, permutations
import json
from math import comb, factorial
from urllib.request import Request, urlopen

DOI = "10.1609/aaai.v37i5.25705"
TITLE = "How to Cut a Discrete Cake Fairly"
# Every good is valued only by its designated agent. Each agent values two goods.
VALUERS = (2, 2, 1, 1, 0, 0)
AGENTS = (0, 1, 2)


def check_source():
    request = Request(
        f"https://api.crossref.org/works/{DOI}",
        headers={"User-Agent": "UnsolvedScience-SpecAudit-FAIR-10034/1.0"},
    )
    with urlopen(request, timeout=20) as response:
        work = json.load(response)["message"]
    assert work["DOI"].casefold() == DOI
    assert work["title"][0].casefold() == TITLE.casefold()
    print(f"Crossref: {work['DOI']} | {work['title'][0]}")


def envy_gap(order, internal_cuts):
    cuts = (0, *internal_cuts, len(VALUERS))
    bundles = {
        agent: VALUERS[start:stop]
        for agent, start, stop in zip(order, cuts[:-1], cuts[1:], strict=True)
    }
    return max(
        bundle.count(i) - bundles[i].count(i)
        for i in AGENTS
        for bundle in bundles.values()
    )


def verify_witness():
    cut_vectors = tuple(
        combinations_with_replacement(range(len(VALUERS) + 1), len(AGENTS) - 1)
    )
    assert len(cut_vectors) == comb(len(VALUERS) + len(AGENTS) - 1, len(AGENTS) - 1) == 28
    fixed_order = (0, 2, 1)
    assert all(envy_gap(fixed_order, cuts) > 1 for cuts in cut_vectors)
    print("Fixed order (0, 2, 1): none of 28 cut vectors satisfies EF1.")

    # For binary additive valuations EF1 is exactly a pairwise envy gap at most 1.
    assert envy_gap((2, 1, 0), (2, 4)) == 0
    print("Flexible order (2, 1, 0) and cuts (2, 4): exact envy-freeness.")

    encoded_candidates = tuple(
        (order, cuts) for order in permutations(AGENTS) for cuts in cut_vectors
    )
    assert len(encoded_candidates) == factorial(len(AGENTS)) * len(cut_vectors) == 168


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true", help="Run exact checks only")
    args = parser.parse_args()
    if not args.offline:
        check_source()
    verify_witness()


if __name__ == "__main__":
    main()
