#!/usr/bin/env python3
"""Check equal wetting observables and opposite thin-film growth rates."""

import argparse
from fractions import Fraction
import json
import re
from urllib.parse import quote
from urllib.request import Request, urlopen


REFERENCES = {
    "10.1002/macp.202200375": "Open Questions that Can Bridge Intermolecular Interactions",
    "10.1103/physrevlett.86.5534": "Dewetting Patterns and Molecular Forces",
}


def normalize(title):
    return " ".join(re.findall(r"[a-z0-9]+", title.casefold()))


def check_references():
    for doi, expected_title in REFERENCES.items():
        request = Request(
            "https://api.crossref.org/works/" + quote(doi, safe="/"),
            headers={"User-Agent": "UnsolvedScience-PHYS-21268/1.0"},
        )
        with urlopen(request, timeout=20) as response:
            record = json.load(response)["message"]
        title = record["title"][0]
        if record["DOI"].casefold() != doi or not normalize(title).startswith(
            normalize(expected_title)
        ):
            raise ValueError(f"Unexpected Crossref record for {doi}: {title}")
        print(f"Crossref {doi}: {title}")


def potential(x, strength):
    denominator = 1 + x * x
    return -1 / denominator + strength * x * x * (x - 1) ** 2 / denominator**4


def observables(strength, surface_tension, wavenumber):
    # x = h - 1, so the target flat film h = 2 has x = 1. The perturbation is
    # (x - 1)^2 times a smooth prefactor. It changes only the second and higher
    # derivatives at this point, contributing twice the prefactor to Phi''.
    x = Fraction(1)
    denom = 1 + x * x
    first_derivative = 2 * x / denom**2
    curvature = 2 * (1 - 3 * x * x) / denom**3 + 2 * strength * x * x / denom**4
    k_squared = wavenumber**2
    return (
        potential(x, strength),
        -first_derivative,
        curvature,
        -k_squared * (surface_tension * k_squared + curvature),
    )


def check_counterexample():
    surface_tension = Fraction(64)
    wavenumber = Fraction(1, 16)
    # The first term is >= -1 with equality only at x = 0. For each
    # nonnegative strength the added term is >= 0 and vanishes at x = 0.
    # At infinity it is O(x^-4), leaving the leading -x^-2 tail unchanged.
    minima = tuple(potential(Fraction(0), strength) for strength in (0, 8))
    assert minima == (-1, -1)
    contact_cosines = tuple(1 + minimum / surface_tension for minimum in minima)
    assert contact_cosines == (Fraction(63, 64), Fraction(63, 64))

    base = observables(0, surface_tension, wavenumber)
    perturbed = observables(8, surface_tension, wavenumber)
    assert base[:2] == perturbed[:2] == (-Fraction(1, 2), -Fraction(1, 2))
    assert (base[2], perturbed[2]) == (-Fraction(1, 2), Fraction(1, 2))
    assert (base[3], perturbed[3]) == (Fraction(1, 1024), -Fraction(3, 1024))
    print(f"Shared cos(theta): {contact_cosines[0]}")
    print(f"Shared potential and disjoining pressure at h=2: {base[0]}, {base[1]}")
    print(f"Growth rates at k={wavenumber}: {base[3]}, {perturbed[3]}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true", help="Run the exact checks only.")
    args = parser.parse_args()
    if not args.offline:
        check_references()
    check_counterexample()


if __name__ == "__main__":
    main()
