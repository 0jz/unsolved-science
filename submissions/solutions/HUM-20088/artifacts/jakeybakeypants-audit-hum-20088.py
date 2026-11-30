#!/usr/bin/env python3
"""Check whether two resonant frequencies identify tongue-to-tongue coupling."""

import argparse
from fractions import Fraction
import json
from urllib.request import Request, urlopen

# Open-under-side mean frequencies (Hz), Herrera-Castro et al., Table 5.
# These means calibrate illustrative models. No fitted physical parameters
# or historical tuning are inferred from the construction.
FREQUENCIES = {
    "Cipactli": ("141.84", "221.59"),
    "Malinalco": ("110.18", "167.20"),
    "Tlaxcala": ("389.55", "479.41"),
}
DOIS = (
    ("10.46926/musmat.2022v6n1.1-11", "three open questions"),
    ("10.21829/myb.2019.2511690", "wood identification and acoustic analysis"),
)


def check_crossref():
    for doi, title_prefix in DOIS:
        request = Request(
            f"https://api.crossref.org/works/{doi}",
            headers={"Accept": "application/json"},
        )
        with urlopen(request, timeout=20) as response:
            article = json.load(response)["message"]
        if (
            article["DOI"].lower() != doi
            or not article["title"][0].strip().casefold().startswith(title_prefix)
        ):
            raise ValueError(f"Crossref returned an unexpected article record for {doi}")
        print(f"Crossref DOI and title confirmed for {doi}")


def check_same_frequencies():
    cosine, sine = Fraction(3, 5), Fraction(4, 5)
    assert cosine**2 + sine**2 == 1
    for name, (frequency_low, frequency_high) in FREQUENCIES.items():
        low = Fraction(frequency_low) ** 2
        high = Fraction(frequency_high) ** 2
        assert 0 < low < high

        # In mass-normalized tongue coordinates, rotate diag(low, high)
        # through an exact nontrivial orthogonal change of its eigenvectors.
        # Both models stay in the same measurement coordinates. Entries are
        # scaled by the common factor (2*pi)^2.
        first = cosine**2 * low + sine**2 * high
        second = sine**2 * low + cosine**2 * high
        coupling = cosine * sine * (low - high)
        assert coupling != 0
        assert first + second == low + high
        assert first * second - coupling**2 == low * high

        # With initial displacement (1, 0) and velocity (0, 0), the second
        # coordinate initially accelerates only in the coupled model.
        print(
            f"{name}: both spectra are ({frequency_low}, {frequency_high}) Hz. "
            f"Scaled cross-acceleration is 0 or {-coupling}."
        )
    print("[PASS] Matching both frequencies does not identify coupling")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true", help="Run the exact model checks only.")
    args = parser.parse_args()
    if not args.offline:
        check_crossref()
    check_same_frequencies()
