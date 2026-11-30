#!/usr/bin/env python3
"""Check what buildings-only attribution labels lose in Duggan's cases."""

import argparse
from collections import Counter, defaultdict
from fractions import Fraction
import json
from urllib.request import Request, urlopen

DOI = "10.7202/1049405ar"

# Selected roles and dates from Duggan, pp. 20–23. The booleans indicate
# whether the cited account assigns that specific role to Howard.
ROLE_EVIDENCE = (
    ("St. Andrew's, Toronto", "original construction, 1830–1831", False),
    ("St. Andrew's, Toronto", "enlargement and spire, 1840", True),
    ("St. John's, Jordan", "original building plans", False),
    ("St. John's, Jordan", "gallery pier design, 1843", True),
    ("St. James, Dundas", "original design, 1841", True),
)


def check_crossref():
    request = Request(
        f"https://api.crossref.org/works/{DOI}",
        headers={"Accept": "application/json"},
    )
    with urlopen(request, timeout=20) as response:
        article = json.load(response)["message"]
    if (
        article["DOI"].lower() != DOI
        or "the churches of john g. howard" not in article["title"][0].casefold()
    ):
        raise ValueError("Crossref returned an unexpected article record")
    print(f"Crossref DOI and title confirmed for {DOI}")


def check_roles():
    by_building = defaultdict(Counter)
    by_role = defaultdict(Counter)
    for building, role, attributed in ROLE_EVIDENCE:
        by_building[building][attributed] += 1
        by_role[building, role][attributed] += 1

    def accuracy_ceiling(counts_by_key):
        best = sum(max(counts.values()) for counts in counts_by_key.values())
        return Fraction(best, len(ROLE_EVIDENCE))

    assert accuracy_ceiling(by_building) == Fraction(3, 5)
    assert accuracy_ceiling(by_role) == 1
    print("[PASS] Building-only role attribution is capped at 3/5 on the five documented records")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true", help="Check the documented roles only.")
    args = parser.parse_args()
    if not args.offline:
        check_crossref()
    check_roles()
