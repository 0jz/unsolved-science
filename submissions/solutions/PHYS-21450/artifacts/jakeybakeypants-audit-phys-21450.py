#!/usr/bin/env python3
"""Exact synthetic verification fixture for PHYS-21450."""
import argparse
import json
from fractions import Fraction
from urllib.request import urlopen

WORK = 'W2125015141'
TITLE = 'Some Experiences, Thoughts, Ideas and Open Questions Relating to Applied Thermodynamics'


def verify_fixture():
    inputs = (Fraction(4), Fraction(3))
    output = Fraction(2)
    reference = Fraction(1)
    heat = Fraction(1)
    assert heat - heat == 0
    generations = [heat / output - heat / hot for hot in inputs]
    destroyed = [reference * generation for generation in generations]
    heat_exergy = [
        heat * (1 - reference / hot) - heat * (1 - reference / output)
        for hot in inputs
    ]
    assert all(generation > 0 for generation in generations)
    assert destroyed == heat_exergy == [Fraction(1, 4), Fraction(1, 6)]
    print("Same unit heat input and output; exergy destruction 1/4 and 1/6.")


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
