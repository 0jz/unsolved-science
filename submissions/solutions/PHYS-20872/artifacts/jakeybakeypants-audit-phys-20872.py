#!/usr/bin/env python3
"""Check heat-transfer coefficient aggregation with synthetic tube-zone data."""

import argparse
import json
from fractions import Fraction
from urllib.error import URLError
from urllib.request import Request, urlopen

DOI = "10.1016/0894-1777(92)90021-V"
TITLE = (
    "Overlooked factors and unsolved problems in experimental research "
    "on condensation heat transfer"
)


def coefficients(zones):
    """Each zone provides area in m², driving temperature in K, and flux in W/m²."""
    area_total = sum(area for area, _, _ in zones)
    area_times_delta_t = sum(area * delta_t for area, delta_t, _ in zones)
    duty = sum(area * flux for area, _, flux in zones)
    effective = Fraction(duty, area_times_delta_t)
    local_mean = sum(area * Fraction(flux, delta_t) for area, delta_t, flux in zones)
    return effective, local_mean / area_total, duty, area_times_delta_t


def verify_fixture():
    uniform = ((1, 4, 12), (1, 4, 12))
    nonuniform = ((1, 2, 12), (1, 6, 12))
    if coefficients(uniform) != (3, 3, 24, 8):
        raise AssertionError("The isothermal control must give matching coefficients")

    effective, local_mean, duty, area_times_delta_t = coefficients(nonuniform)
    if (effective, local_mean, duty, area_times_delta_t) != (3, 4, 24, 8):
        raise AssertionError("Incorrect exact coefficients or heat duty")
    if effective * area_times_delta_t != duty or local_mean * area_times_delta_t != 32:
        raise AssertionError("Incorrect reconstructed heat duties")

    candidate, baseline = Fraction(3), Fraction(4)
    effective_errors = (abs(candidate - effective), abs(baseline - effective))
    local_errors = (abs(candidate - local_mean), abs(baseline - local_mean))
    if effective_errors != (0, 1) or local_errors != (1, 0):
        raise AssertionError("Expected an exact reversal of the absolute-error ranking")

    print(f"Nonisothermal case: effective H={effective}, area mean of local h={local_mean}")
    print(f"Heat duty: fixture reference {duty} W, reconstructed {effective * area_times_delta_t} W "
          f"or {local_mean * area_times_delta_t} W, respectively")
    print(f"Candidate/baseline absolute errors: effective ({effective_errors[0]}, "
          f"{effective_errors[1]}), local mean ({local_errors[0]}, {local_errors[1]})")


def verify_crossref():
    request = Request(
        f"https://api.crossref.org/works/{DOI}",
        headers={"User-Agent": "PHYS-20872-submission-audit/1.0"},
    )
    with urlopen(request, timeout=15) as response:
        work = json.load(response)["message"]
    if work["DOI"].casefold() != DOI.casefold() or TITLE.casefold() not in {
        title.casefold() for title in work["title"]
    }:
        raise ValueError("Crossref DOI or title differs from the expected publication")
    print(f"Crossref verified: {work['DOI']}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true", help="Run only the exact fixture")
    options = parser.parse_args()
    verify_fixture()
    if not options.offline:
        try:
            verify_crossref()
        except (OSError, URLError, ValueError, KeyError) as error:
            parser.exit(1, f"Live Crossref verification failed: {error}\n")


if __name__ == "__main__":
    main()
