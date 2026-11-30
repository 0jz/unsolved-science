#!/usr/bin/env python3
"""Compare a no-difference test with an equivalence test on paired outcomes."""

import argparse
from fractions import Fraction
import json
from math import comb
from urllib.request import Request, urlopen

DOI = "10.1515/jlt-2018-0011"
# Synthetic differences in arbitrary units. Neither series is an emotion study.
NARROW = (-1, 1) * 6
WIDE = (-6, 6) * 6
MARGIN = 2
ALPHA = Fraction(1, 20)


def check_crossref():
    request = Request(
        f"https://api.crossref.org/works/{DOI}",
        headers={"Accept": "application/json"},
    )
    with urlopen(request, timeout=20) as response:
        article = json.load(response)["message"]
    if (
        article["DOI"].lower() != DOI
        or not article["title"][0].casefold().startswith("the paradox of fiction")
    ):
        raise ValueError("Crossref returned an unexpected article record")
    print(f"Crossref DOI and title confirmed for {DOI}")


def upper_sign_tail(n, count):
    return Fraction(sum(comb(n, k) for k in range(count, n + 1)), 2**n)


def check_evidence():
    for name, differences in (("narrow", NARROW), ("wide", WIDE)):
        assert not any(value in (-MARGIN, 0, MARGIN) for value in differences)
        n = len(differences)
        positive = sum(value > 0 for value in differences)
        zero_test = min(1, 2 * upper_sign_tail(n, max(positive, n - positive)))
        lower_test = upper_sign_tail(n, sum(value > -MARGIN for value in differences))
        upper_test = upper_sign_tail(n, sum(value < MARGIN for value in differences))
        equivalence_p = max(lower_test, upper_test)

        assert zero_test == 1
        expected = Fraction(1, 4096) if name == "narrow" else Fraction(1255, 2048)
        assert equivalence_p == expected
        assert (equivalence_p < ALPHA) == (name == "narrow")
        print(f"{name}: two-sided zero-median p={zero_test}, equivalence p={equivalence_p}")
    print("[PASS] The same no-difference result permits different equivalence conclusions")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true", help="Check the exact synthetic cases only.")
    args = parser.parse_args()
    if not args.offline:
        check_crossref()
    check_evidence()
