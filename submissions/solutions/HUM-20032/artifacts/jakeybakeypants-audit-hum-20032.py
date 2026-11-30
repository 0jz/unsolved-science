#!/usr/bin/env python3
"""Check what marginal agreement ratings reveal about joint endorsement."""

import argparse
from collections import Counter
from fractions import Fraction
import json
from urllib.request import Request, urlopen

DOI = "10.1111/j.1533-6077.2006.00109.x"
MIDPOINT = 4

# Synthetic ratings on a 1–7 scale. These are not observed study responses.
MEMBERSHIP = (6, 6, 4, 4)
NONMEMBERSHIP = (6, 6, 4, 4)


def check_crossref():
    request = Request(
        f"https://api.crossref.org/works/{DOI}",
        headers={"Accept": "application/json"},
    )
    with urlopen(request, timeout=20) as response:
        article = json.load(response)["message"]
    title = article["title"][0].casefold()
    if article["DOI"].lower() != DOI or "meaning" not in title or "water" not in title:
        raise ValueError("Crossref returned an unexpected article record")
    print(f"Crossref DOI and title confirmed for {DOI}")


def check_pairing():
    coendorsement = []
    for negative_ratings in (NONMEMBERSHIP, tuple(reversed(NONMEMBERSHIP))):
        assert Counter(negative_ratings) == Counter(NONMEMBERSHIP)
        pairs = tuple(zip(MEMBERSHIP, negative_ratings, strict=True))
        strict = Fraction(
            sum(min(pair) > MIDPOINT for pair in pairs), len(pairs)
        )
        inclusive = Fraction(
            sum(min(pair) >= MIDPOINT for pair in pairs), len(pairs)
        )
        coendorsement.append((strict, inclusive))

    assert Fraction(sum(MEMBERSHIP), len(MEMBERSHIP)) == 5
    assert Fraction(sum(NONMEMBERSHIP), len(NONMEMBERSHIP)) == 5
    assert coendorsement == [(Fraction(1, 2), 1), (0, 1)]
    print("Both rating marginals have mean 5 in both pairings.")
    print("[PASS] Joint strict endorsement is 1/2 or 0. Including midpoint gives 1 in both.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true", help="Check the exact rating fixture only.")
    args = parser.parse_args()
    if not args.offline:
        check_crossref()
    check_pairing()
