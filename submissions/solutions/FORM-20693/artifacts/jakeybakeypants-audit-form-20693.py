#!/usr/bin/env python3
"""Reproduce the fixed-leaf tree-class ambiguity in FORM-20693."""
import argparse
import json
from itertools import combinations, product
from urllib.error import URLError
from urllib.request import Request, urlopen

DOI = "10.1134/S0001434625601121"
TITLE = "A Solution of the Open Problem on Total Irregularity of Trees with Specified Leaves"


def check_crossref():
    request = Request(
        f"https://api.crossref.org/works/{DOI}",
        headers={"User-Agent": "UnsolvedScience-FORM-20693/1.0"},
    )
    with urlopen(request, timeout=15) as response:
        work = json.load(response)["message"]
    if work["DOI"].casefold() != DOI.casefold() or " ".join(work["title"][0].split()) != TITLE:
        raise ValueError("Crossref DOI or title differs from the cited work")
    print(f"Crossref verified {work['DOI']} — {work['title'][0]}")


def check_extrema():
    # Prüfer codes biject with labeled trees. Each vertex's degree equals
    # one plus its occurrence count, so decoding edge lists is unnecessary.
    order, leaves = 7, 5
    all_scores = set()
    chemical_scores = set()
    for code in product(range(order), repeat=order - 2):
        degrees = [1] * order
        for vertex in code:
            degrees[vertex] += 1
        if degrees.count(1) != leaves:
            continue
        score = sum(abs(a - b) for a, b in combinations(degrees, 2))
        all_scores.add(score)
        if max(degrees) <= 4:
            chemical_scores.add(score)
    if (all_scores, chemical_scores) != ({26, 28}, {26}):
        raise ValueError(f"Unexpected score sets: {all_scores}, {chemical_scores}")
    print("n=7, leaves=5: unrestricted scores [26, 28], chemical scores [26]")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true", help="Skip the live Crossref check")
    args = parser.parse_args()
    check_extrema()
    if not args.offline:
        try:
            check_crossref()
        except (URLError, TimeoutError, ValueError, KeyError, IndexError) as error:
            parser.exit(1, f"Live Crossref check failed: {error}\n")


if __name__ == "__main__":
    main()
