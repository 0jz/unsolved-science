#!/usr/bin/env python3
"""Exact synthetic verification fixture for PHYS-20870."""
import argparse
import json
from fractions import Fraction
from urllib.request import urlopen

DOI = '10.2307/1369119'
TITLE = 'The Nonbreeding Distribution of the Black Swift: A Clue from Colombia and Unsolved Problems'


def verify_fixture():
    candidates = (
        ((Fraction(1, 2), Fraction(1, 2)), (Fraction(1, 2), Fraction(1, 2))),
        ((Fraction(1, 4), Fraction(3, 4)), (Fraction(1), Fraction(1, 3))),
    )
    observed = []
    for regions, recovery in candidates:
        assert sum(regions) == 1 and all(0 <= p <= 1 for p in recovery)
        returned = tuple(p * r for p, r in zip(regions, recovery))
        observed.append((*returned, 1 - sum(returned)))
    assert observed == [(Fraction(1, 4), Fraction(1, 4), Fraction(1, 2))] * 2
    assert candidates[0][0] != candidates[1][0]
    print("Different winter-region proportions; identical recovery outcomes (1/4, 1/4, 1/2).")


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
