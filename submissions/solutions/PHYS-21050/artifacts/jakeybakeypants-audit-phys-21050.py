#!/usr/bin/env python3
"""Exact synthetic verification fixture for PHYS-21050."""
import argparse
import json
from fractions import Fraction
from urllib.request import urlopen

DOI = '10.1007/s10948-006-0212-5'
TITLE = 'Microwave Surface Impedance and Complex Conductivity of High-T c Single Crystals: Current State and Unsolved Problems'


def verify_fixture():
    def conductivity(resistance, reactance):
        real = resistance**2 - reactance**2
        imaginary = 2 * resistance * reactance
        squared_modulus = real**2 + imaginary**2
        return Fraction(imaginary, squared_modulus), Fraction(real, squared_modulus)

    resistance = 1
    first, second = (2, 3), (3, 4)
    assert first[1] - first[0] == second[1] - second[0] == 1
    assert conductivity(resistance, first[0]) == (Fraction(4, 25), Fraction(-3, 25))
    assert conductivity(resistance, second[0]) == (Fraction(3, 50), Fraction(-2, 25))
    print("Matching R and delta X; first-point conductivities (4-3i)/25 and (3-4i)/50.")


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
