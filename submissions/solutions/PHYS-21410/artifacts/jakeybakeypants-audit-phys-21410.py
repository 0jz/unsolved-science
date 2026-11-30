#!/usr/bin/env python3
"""Exact synthetic verification fixture for PHYS-21410."""
import argparse
import json
from fractions import Fraction
from urllib.request import urlopen

DOI = '10.61308/mozy1648'
TITLE = 'Recent trends and open questions regarding the effects of microplastics on soil, plants and soil microorganisms'


def verify_fixture():
    radii = ((1, 12), (9, 10))
    counts = [len(mixture) for mixture in radii]
    volumes = [sum(radius**3 for radius in mixture) for mixture in radii]
    areas = [sum(radius**2 for radius in mixture) for mixture in radii]
    assert counts == [2, 2]
    assert volumes == [1729, 1729]
    assert areas == [145, 181]
    assert Fraction(*areas) == Fraction(145, 181)
    print("Equal count and mass; ratio of geometric surface areas 145/181.")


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
