#!/usr/bin/env python3
"""Exact FAIR-10016 witnesses for fairness and fixed recipient order."""

import argparse
from fractions import Fraction as Q
from itertools import permutations
import json
from urllib.error import URLError
from urllib.request import Request, urlopen


DOI = "10.1007/s00355-020-01256-0"
TITLE = "Truthful fair division without free disposal"
AGENTS = (0, 1, 2)
THIRDS = tuple((Q(i, 3), Q(i + 1, 3)) for i in AGENTS)


def check_source():
    request = Request(
        f"https://api.crossref.org/works/{DOI}",
        headers={"User-Agent": "UnsolvedScience-FAIR-10016-spec-audit/1.0"},
    )
    with urlopen(request, timeout=15) as response:
        work = json.load(response)["message"]
    if work["DOI"].lower() != DOI or TITLE.casefold() not in {
        title.casefold() for title in work["title"]
    }:
        raise ValueError("Crossref DOI or title mismatch")
    print(f"Crossref DOI and title verified: {DOI}")


def utility(support, piece):
    lo, hi = support
    overlap = max(Q(0), min(hi, piece[1]) - max(lo, piece[0]))
    return overlap / (hi - lo)


def check_witnesses():
    supports = ((Q(0), Q(1)), (Q(0), Q(1, 2)), THIRDS[2])
    matrix = tuple(
        tuple(utility(support, piece) for piece in THIRDS) for support in supports
    )
    own = tuple(matrix[i][i] for i in AGENTS)
    if own != (Q(1, 3), Q(1, 3), Q(1)) or matrix[1][0] != Q(2, 3):
        raise SystemExit("Fairness witness failed")
    print("Proportional shares:", ", ".join(map(str, own)))
    print(f"Agent 2 values agent 1's share at {matrix[1][0]}: envy-free FAIL")

    excluded = 0
    for order in permutations(AGENTS):
        first, middle, last = order
        supports = {first: THIRDS[2], middle: THIRDS[1], last: THIRDS[0]}
        # A positive first share requires the first cut past the start of
        # first's support. A positive last share requires the second cut
        # before the end of last's support. The cuts must be nondecreasing.
        lower_first_cut = supports[first][0]
        upper_second_cut = supports[last][1]
        if lower_first_cut < upper_second_cut:
            raise SystemExit("Fixed order was not ruled out by the cut bounds")
        # Reverse order allocates the entire cake with each agent's value 1.
        allocation = dict(zip(reversed(order), THIRDS))
        if any(utility(supports[i], allocation[i]) != 1 for i in AGENTS):
            raise SystemExit("Adaptive-order witness failed")
        excluded += 1
    if excluded != 6:
        raise SystemExit("Recipient order enumeration failed")
    print(f"Fixed recipient orders ruled out by their reverse-support profiles: {excluded}/6")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true", help="skip the live DOI check")
    args = parser.parse_args()
    if not args.offline:
        try:
            check_source()
        except (URLError, TimeoutError, KeyError, ValueError) as exc:
            parser.exit(1, f"Crossref lookup failed: {exc}\n")
    check_witnesses()


if __name__ == "__main__":
    main()
