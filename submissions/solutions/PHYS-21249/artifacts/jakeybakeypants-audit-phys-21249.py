#!/usr/bin/env python3
"""Verify residual-salt and charge-fraction aliasing in the viscosity fit."""

import argparse
from fractions import Fraction
import json
from urllib.request import Request, urlopen


DOI_URL = "https://doi.org/10.1007/s13367-024-00115-z"


def check_reference():
    request = Request(
        f"https://api.openalex.org/works/{DOI_URL}",
        headers={"User-Agent": "UnsolvedScience-PHYS-21249/1.0"},
    )
    with urlopen(request, timeout=20) as response:
        record = json.load(response)
    title = record["title"]
    if record["doi"].casefold() != DOI_URL or not title.casefold().startswith(
        "solution rheology of poly(ionic liquid)s"
    ):
        raise ValueError(f"Unexpected OpenAlex record: {title}")
    print(f"OpenAlex {DOI_URL}: {title}")


def screening_factor(concentration, added_salt, charge_fraction, residual_salt):
    return 1 + 2 * (added_salt + residual_salt) / (charge_fraction * concentration)


def check_control():
    cases = ((Fraction(1, 2), Fraction(1, 4)), (Fraction(1, 4), Fraction(1, 8)))
    common_ratio = Fraction(1, 2)
    assert all(residual / charge == common_ratio for charge, residual in cases)
    # At zero added salt, the factor is 1+2*(residual/charge)/concentration.
    # The shared ratio proves equality for all nominally salt-free concentrations.
    for c in (Fraction(1, 2), Fraction(1), Fraction(2)):
        assert tuple(screening_factor(c, 0, *case) for case in cases) == (
            1 + 2 * common_ratio / c,
            1 + 2 * common_ratio / c,
        )
    c = Fraction(1)
    dose = Fraction(1, 4)
    responses = []
    for charge, residual in cases:
        undosed = screening_factor(c, 0, charge, residual)
        dosed = screening_factor(c, dose, charge, residual)
        # V scales with the factor to the -3/4 power. The fourth power of
        # the paired viscosity ratio therefore involves integer powers only.
        responses.append((undosed / dosed) ** 3)
        transformed_response = dosed / undosed - 1
        recovered_charge = 2 * dose / (transformed_response * (c + 2 * common_ratio))
        assert recovered_charge == charge
        assert common_ratio * recovered_charge == residual
    assert responses == [Fraction(8, 27), Fraction(1, 8)]
    print("Nominally salt-free viscosity curves coincide for every concentration.")
    print(f"Paired dosed-to-undosed viscosity ratios to the fourth power: {responses[0]}, {responses[1]}.")
    print("The paired response recovers both charge fraction and residual salt in the control.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true", help="Run the exact checks only.")
    args = parser.parse_args()
    if not args.offline:
        check_reference()
    check_control()


if __name__ == "__main__":
    main()
