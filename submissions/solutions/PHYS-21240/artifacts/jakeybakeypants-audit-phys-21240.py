#!/usr/bin/env python3
"""Exact synthetic verification fixture for PHYS-21240."""
import argparse
import json
from fractions import Fraction
from urllib.request import urlopen

DOI = '10.1186/1741-7007-11-118'
TITLE = 'Open questions: some unresolved issues in biodiversity'


def verify_fixture():
    baseline = (7, 1)
    outcomes = (baseline, (1, 7))
    assert all(sorted(outcome) == sorted(baseline) for outcome in outcomes)
    distances = [
        Fraction(sum(abs(a - b) for a, b in zip(baseline, outcome)),
                 sum(baseline) + sum(outcome))
        for outcome in outcomes
    ]
    assert distances == [0, Fraction(3, 4)]
    print("Same species and sorted counts; species-aligned dissimilarities 0 and 3/4.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true", help="Run only the exact fixture")
    args = parser.parse_args()
    verify_fixture()
    if not args.offline:
        try:
            with urlopen(f"https://api.openalex.org/works/https://doi.org/{DOI}", timeout=15) as response:
                work = json.load(response)
            if (work["doi"].casefold() != f"https://doi.org/{DOI}"
                    or work["display_name"].casefold() != TITLE.casefold()):
                raise ValueError("OpenAlex DOI or title mismatch")
            print(f"OpenAlex verified: {work['id']}")
        except (OSError, ValueError, KeyError, AttributeError) as error:
            parser.exit(1, f"Live OpenAlex verification failed: {error}\n")


if __name__ == "__main__":
    main()
