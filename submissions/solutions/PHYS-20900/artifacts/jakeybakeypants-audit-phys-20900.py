#!/usr/bin/env python3
"""Exact synthetic verification fixture for PHYS-20900."""
import argparse
import json
from fractions import Fraction
from urllib.request import urlopen

WORK = 'W2109406948'
TITLE = 'Unsolved Problems in the Evolution of Interacting Binary Stars'


def verify_fixture():
    donor, core, companion = (Fraction(2), Fraction(1), Fraction(1))
    initial_separation, radius = Fraction(2), Fraction(1)
    pairs = ((Fraction(1, 2), Fraction(1)), (Fraction(1), Fraction(1, 2)))
    outcomes = []
    for efficiency, structure in pairs:
        energy = donor * (donor - core) / (structure * radius)
        initial_orbital_magnitude = donor * companion / (2 * initial_separation)
        final_orbital_magnitude = energy / efficiency + initial_orbital_magnitude
        separation = core * companion / (2 * final_orbital_magnitude)
        assert efficiency * structure == Fraction(1, 2)
        assert efficiency * (final_orbital_magnitude - initial_orbital_magnitude) == energy
        outcomes.append((separation, energy))
    assert outcomes == [(Fraction(1, 9), 2), (Fraction(1, 9), 4)]
    print("Same final separation 1/9; envelope binding energies 2 versus 4.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true", help="Run only the exact fixture")
    args = parser.parse_args()
    verify_fixture()
    if not args.offline:
        try:
            with urlopen(f"https://api.openalex.org/works/{WORK}", timeout=15) as response:
                work = json.load(response)
            if (work["id"] != f"https://openalex.org/{WORK}"
                    or work["display_name"].casefold() != TITLE.casefold()):
                raise ValueError("OpenAlex work ID or title mismatch")
            print(f"OpenAlex verified: {work['id']}")
        except (OSError, ValueError, KeyError, AttributeError) as error:
            parser.exit(1, f"Live OpenAlex verification failed: {error}\n")


if __name__ == "__main__":
    main()
