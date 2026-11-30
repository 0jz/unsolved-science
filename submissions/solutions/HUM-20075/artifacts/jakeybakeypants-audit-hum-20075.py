#!/usr/bin/env python3
"""Test whether collinear landmarks identify an affine map registration."""

import argparse
from fractions import Fraction
import json
from urllib.request import Request, urlopen

DOI = "10.48248/issn.2037-741x/769"

# Synthetic planar control points in metres. These are not Salonika coordinates.
STREET_CONTROLS = ((0, 0), (100, 0), (250, 0))
OFF_STREET_TARGET = (60, 40)


def check_openalex():
    request = Request(
        f"https://api.openalex.org/works/https://doi.org/{DOI}",
        headers={"Accept": "application/json"},
    )
    with urlopen(request, timeout=20) as response:
        record = json.load(response)
    title = record["display_name"].casefold().replace("’", "'")
    if (
        record["id"] != "https://openalex.org/W4407188969"
        or record["doi"].lower() != f"https://doi.org/{DOI}"
        or "salonika's lost synagogues" not in title
    ):
        raise ValueError("OpenAlex returned an unexpected article record")
    print(f"OpenAlex DOI and title confirmed for {DOI}")


def register(point, shear):
    x, y = point
    # The affine linear part has determinant one for all shear values.
    return (x + shear * y, y)


def check_ambiguity():
    shear_a, shear_b = Fraction(-1, 4), Fraction(1, 4)
    for control in STREET_CONTROLS:
        assert register(control, shear_a) == register(control, shear_b) == control

    mapped_a = register(OFF_STREET_TARGET, shear_a)
    mapped_b = register(OFF_STREET_TARGET, shear_b)
    assert mapped_a == (50, 40)
    assert mapped_b == (70, 40)
    distance = abs(mapped_b[0] - mapped_a[0])
    assert distance == 20
    print(f"Both registrations fit all three street controls exactly. Target separation: {distance} m.")

    independent_check = (30, 20)
    target_check = (35, 20)
    assert register(independent_check, shear_b) == target_check
    assert register(independent_check, shear_a) != target_check
    print("[PASS] A held-out off-street control distinguishes the two registrations")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true", help="Run the synthetic fixture only.")
    args = parser.parse_args()
    if not args.offline:
        check_openalex()
    check_ambiguity()
