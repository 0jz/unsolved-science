#!/usr/bin/env python3
"""Exact synthetic verification fixture for PHYS-21300."""
import argparse
import json
from fractions import Fraction
from urllib.request import urlopen

DOI = '10.1103/pp7h-ljy8'
TITLE = 'Crystal phase of III-V ternary nanowires: Control parameters and open questions'


def verify_fixture():
    # On a=x the coupled rule becomes 2*x >= 1. Dividing the
    # affine difference by 2 gives the composition-only rule.
    coupled_on_diagonal = (2, -1)
    composition_only = (Fraction(1), Fraction(-1, 2))
    assert tuple(Fraction(coefficient, 2) for coefficient in coupled_on_diagonal) == composition_only
    x, angle = Fraction(1, 4), Fraction(1)
    assert x + angle >= 1 and x < Fraction(1, 2)
    print("Both classifiers agree along a=x and disagree at (x,a)=(1/4,1).")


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
