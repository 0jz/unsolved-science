#!/usr/bin/env python3
"""Exact fixed-spin 220-mode acceptance fixture for PHYS-21515.

Carullo et al. Eq. (1) uses omega and tau in the single-mode strain.
Eq. (7) applies multiplicative shifts to each. At fixed dimensionless spin,
the Kerr mode's dimensionless constants W = M*omega_Kerr and T = tau_Kerr/M
do not depend on M. The fixture works with coefficients of W and T, so no
numerical Kerr eigenvalue or approximate strain evaluation is needed.
"""

import argparse
import json
from fractions import Fraction
from urllib.error import URLError
from urllib.request import Request, urlopen

DOI = "10.1103/PhysRevD.98.104020"
TITLE = "Empirical tests of the black hole no-hair conjecture using gravitational-wave observations"


def scaled_observables(mass, frequency_shift, damping_shift):
    return (1 + frequency_shift) / mass, (1 + damping_shift) * mass


def recover_shifts(anchored_mass, observables):
    scaled_frequency, scaled_damping_time = observables
    return anchored_mass * scaled_frequency - 1, scaled_damping_time / anchored_mass - 1


def verify_fixture():
    anchored_mass = Fraction(60)
    alternative_mass = Fraction(48)
    kerr_shifts = (Fraction(0), Fraction(0))
    injected_shifts = (Fraction(1, 4), Fraction(-1, 5))

    shifted = scaled_observables(anchored_mass, *injected_shifts)
    unanchored_kerr = scaled_observables(alternative_mass, *kerr_shifts)
    if shifted != unanchored_kerr or shifted != (Fraction(1, 48), Fraction(48)):
        raise AssertionError("Expected identical exact scaled observables")

    anchored_kerr = scaled_observables(anchored_mass, *kerr_shifts)
    recovered_kerr = recover_shifts(anchored_mass, anchored_kerr)
    recovered_shifted = recover_shifts(anchored_mass, shifted)
    if recovered_kerr != kerr_shifts or recovered_shifted != injected_shifts:
        raise AssertionError("The anchored rule must distinguish the two controls")

    print(f"Free-mass collision: omega/W={shifted[0]}, tau/T={shifted[1]}")
    print(f"Anchored Kerr control: shifts=({recovered_kerr[0]}, {recovered_kerr[1]})")
    print(f"Anchored shifted control: shifts=({recovered_shifted[0]}, {recovered_shifted[1]})")


def verify_crossref():
    request = Request(
        f"https://api.crossref.org/works/{DOI}",
        headers={"User-Agent": "PHYS-21515-submission-audit/1.0"},
    )
    with urlopen(request, timeout=15) as response:
        work = json.load(response)["message"]
    if work["DOI"].casefold() != DOI.casefold() or TITLE.casefold() not in {
        title.casefold() for title in work["title"]
    }:
        raise ValueError("Crossref DOI or paper title differs from the expected publication")
    print(f"Crossref verified: {work['DOI']}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true", help="Run only the exact fixture")
    options = parser.parse_args()
    verify_fixture()
    if not options.offline:
        try:
            verify_crossref()
        except (URLError, OSError, ValueError, KeyError) as error:
            parser.exit(1, f"Live Crossref verification failed: {error}\n")


if __name__ == "__main__":
    main()
