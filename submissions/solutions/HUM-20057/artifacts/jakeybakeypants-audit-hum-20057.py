#!/usr/bin/env python3
"""Check a finite-model eligibility ambiguity in HUM-20057."""
import argparse
from collections import Counter
from itertools import product
import json
import urllib.request

DOI = "10.1080/00048402.2014.989398"
TITLE = "Epistemological Open Questions"


def verify_source():
    request = urllib.request.Request(
        f"https://api.crossref.org/works/{DOI}",
        headers={"User-Agent": "unsolved-science-HUM-20057/1.0"},
    )
    with urllib.request.urlopen(request, timeout=15) as response:
        work = json.load(response)["message"]
    if (
        work["DOI"].casefold() != DOI
        or work["title"][0] != TITLE
        or work["author"][0]["family"] != "Greco"
    ):
        raise ValueError("Crossref returned unexpected source metadata")
    print(f"Crossref verified {DOI}: {TITLE}")


def check_case(label, q_predicate, p_predicate, expected):
    counts = Counter(
        (q_predicate(a, b), p_predicate(a, b))
        for a, b in product((False, True), repeat=2)
    )
    cells = tuple(counts[pair] for pair in ((1, 1), (1, 0), (0, 1), (0, 0)))
    forward = all(cells[:2])
    symmetric = all(cells)
    result = (cells, forward, symmetric)
    if result != expected:
        raise AssertionError(f"{label}: expected {expected}, got {result}")
    print(f"{label}: QP,Q~P,~QP,~Q~P={cells}; one-way={forward}; two-way={symmetric}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true", help="skip the Crossref check")
    args = parser.parse_args()

    check_case("reverse implication", lambda a, b: a, lambda a, b: a and b,
               ((1, 1, 0, 2), True, False))
    check_case("independent control", lambda a, b: a, lambda a, b: b,
               ((1, 1, 1, 1), True, True))
    check_case("forward implication control", lambda a, b: a and b, lambda a, b: a,
               ((1, 0, 1, 2), False, False))
    if not args.offline:
        try:
            verify_source()
        except (OSError, ValueError, KeyError, IndexError) as error:
            parser.exit(1, f"Crossref check failed: {error}\n")


if __name__ == "__main__":
    main()
