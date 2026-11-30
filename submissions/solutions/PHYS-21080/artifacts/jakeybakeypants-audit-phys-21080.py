"""Reproduce the PHYS-21080 capacity attribution counterexample.

All charge and uptake values below are synthetic, in mol per mol of initial
host formula units. Run with --offline for the exact calculation alone.
"""

import argparse
import json
from fractions import Fraction
from urllib.error import URLError
from urllib.request import Request, urlopen


SOURCES = {
    "10.1021/acs.chemrev.6b00614": "Odyssey of Multivalent Cathode Materials",
    "10.1039/c9sc02397f": "On the unsuspected role of multivalent metal ions",
}


def check_sources():
    for doi, expected_title in SOURCES.items():
        request = Request(
            f"https://api.crossref.org/works/{doi}",
            headers={"User-Agent": "PHYS-21080-spec-audit/1.0"},
        )
        with urlopen(request, timeout=15) as response:
            record = json.load(response)["message"]
        if record["DOI"].lower() != doi or not record["title"][0].lower().startswith(
            expected_title.lower()
        ):
            raise ValueError(f"Crossref DOI/title mismatch for {doi}")
        print(f"Crossref confirmed {doi}")


def exact_check():
    # Restricted model: 2 electrons per inserted Mg and 1 per inserted proton.
    observed_charge = Fraction(1, 2)
    all_magnesium = (Fraction(1, 4), Fraction(0))
    all_protons = (Fraction(0), Fraction(1, 2))

    for label, (magnesium, protons) in (
        ("Mg-only", all_magnesium),
        ("proton-only", all_protons),
    ):
        charge = 2 * magnesium + protons
        if charge != observed_charge:
            raise ValueError("Witnesses must have the same charge")
        print(f"{label}: Mg={magnesium}, H={protons}, charge={charge}")

    # Every point of this interval is feasible: H = charge - 2*Mg.
    lower_magnesium, upper_magnesium = Fraction(0), observed_charge / 2
    if (lower_magnesium, upper_magnesium) != (Fraction(0), Fraction(1, 4)):
        raise ValueError("Unexpected capacity-only Mg interval")
    print(f"Capacity-only Mg interval: [{lower_magnesium}, {upper_magnesium}]")

    # Example gate: more than half the observed charge attributable to Mg
    # on each half-cycle. Lower Mg and upper charge bounds must be measured.
    threshold = Fraction(1, 2)
    for lower_uptake, expected in (
        (Fraction(0), False),
        (Fraction(1, 8), False),
        (Fraction(3, 16), True),
    ):
        lower_fraction = 2 * lower_uptake / observed_charge
        passed = lower_fraction > threshold
        if passed != expected:
            raise ValueError("Unexpected majority-gate verdict")
        print(f"Mg charge-fraction lower bound {lower_fraction}: pass={passed}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true")
    args = parser.parse_args()
    exact_check()
    if not args.offline:
        try:
            check_sources()
        except (URLError, TimeoutError, ValueError, KeyError) as exc:
            parser.exit(1, f"Live Crossref check failed: {exc}\n")


if __name__ == "__main__":
    main()
