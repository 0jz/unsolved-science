#!/usr/bin/env python3
"""Exact synthetic verification fixture for PHYS-21210."""
import argparse
import json
from fractions import Fraction
from urllib.request import urlopen

DOI = '10.1088/0031-8949/87/04/048001'
TITLE = 'Initial state fluctuations and final state correlations: Status and open questions'


def verify_fixture():
    low, high = Fraction(1, 16), Fraction(3, 16)
    aligned = ((low, low), (high, high))
    reversed_pairs = ((low, high), (high, low))
    assert tuple(sorted(variant) for variant in zip(*aligned)) == tuple(
        sorted(variant) for variant in zip(*reversed_pairs))
    cumulants = []
    for events in (aligned, reversed_pairs):
        marginal_left = sum(left**2 for left, _ in events) / 2
        marginal_right = sum(right**2 for _, right in events) / 2
        joint = sum(left**2 * right**2 for left, right in events) / 2
        cumulants.append(joint - marginal_left * marginal_right)
    assert cumulants == [Fraction(1, 4096), Fraction(-1, 4096)]
    print("Identical marginals and mixed-harmonic cumulants +1/4096 versus -1/4096.")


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
