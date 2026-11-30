#!/usr/bin/env python3
"""Exact synthetic test of Gini as a substitute for SDG indicator 10.1.1."""

import argparse
from fractions import Fraction
from itertools import combinations
import json
from urllib.error import URLError
from urllib.request import Request, urlopen


DOI = "10.5465/amj.2016.4007"
TITLE = "Understanding and Tackling Societal Grand Challenges through Management Research"


def verify_source():
    request = Request(
        f"https://api.crossref.org/works/{DOI}",
        headers={"User-Agent": "UnsolvedScience-SOC-20140-spec-audit/1.0"},
    )
    with urlopen(request, timeout=15) as response:
        work = json.load(response)["message"]
    if work["DOI"].lower() != DOI or TITLE.casefold() not in {
        title.casefold() for title in work["title"]
    }:
        raise ValueError("Crossref DOI or title mismatch")
    print(f"Crossref DOI and title verified: {DOI}")


def gini(incomes):
    total_gap = sum(abs(a - b) for a, b in combinations(incomes, 2))
    return Fraction(total_gap, len(incomes) * sum(incomes))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true", help="skip the live DOI check")
    args = parser.parse_args()

    if not args.offline:
        try:
            verify_source()
        except (URLError, TimeoutError, KeyError, ValueError) as exc:
            parser.exit(1, f"Crossref lookup failed: {exc}\n")

    before = (1, 1, 2, 2, 8)
    after = (1, 1, 4, 4, 6)
    gini_before, gini_after = gini(before), gini(after)
    # With equal population weights, the lowest two of five are the bottom 40%.
    bottom_growth = Fraction(sum(sorted(after)[:2]), sum(sorted(before)[:2])) - 1
    national_growth = Fraction(sum(after), sum(before)) - 1
    # Annualization is strictly increasing for both ratios over the same interval.
    gini_passes = gini_after < gini_before
    relative_growth_passes = bottom_growth > national_growth
    if (gini_before, gini_after, bottom_growth, national_growth) != (
        Fraction(3, 7), Fraction(13, 40), Fraction(0), Fraction(1, 7)
    ) or not gini_passes or relative_growth_passes:
        raise SystemExit("Counterexample regression failed")

    print(f"Gini: {gini_before} -> {gini_after}")
    print(f"Interval growth: bottom 40% = {bottom_growth}, national = {national_growth}")
    print("Gini-only screen: PASS. Target 10.1 relative-growth screen: FAIL.")


if __name__ == "__main__":
    main()
