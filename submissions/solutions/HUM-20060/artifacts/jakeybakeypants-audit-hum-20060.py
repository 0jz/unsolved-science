#!/usr/bin/env python3
"""Test whether mixed witnesses permit a tradition-disjoint evaluation."""

import argparse
from itertools import combinations
import json
from urllib.request import Request, urlopen

DOI = "10.1515/zac-2016-0045"

# Synthetic witness provenance patterns, not actual collations. The ordered
# positions represent the apostles section and the disciples section.
WITNESS_TRADITIONS = {
    "pure A": ("A", "A"),
    "pure B": ("B", "B"),
    "mixed AB": ("A", "B"),
}


def check_crossref():
    request = Request(
        f"https://api.crossref.org/works/{DOI}",
        headers={"Accept": "application/json"},
    )
    with urlopen(request, timeout=20) as response:
        article = json.load(response)["message"]
    if (
        article["DOI"].lower() != DOI
        or article["type"] != "journal-article"
        or not article["title"][0].casefold().startswith("greek lists of the apostles")
    ):
        raise ValueError("Crossref returned an unexpected article record")
    print(f"Crossref DOI and title confirmed for {DOI}")


def shared_traditions(train, test):
    train_sources = {lineage for name in train for lineage in WITNESS_TRADITIONS[name]}
    test_sources = {lineage for name in test for lineage in WITNESS_TRADITIONS[name]}
    return train_sources & test_sources


def check_fixture():
    # The train/test swaps have the same overlap, so fix mixed AB in the test
    # and enumerate every non-empty training set.
    train_options = [
        training
        for count in (1, 2)
        for training in combinations(("pure A", "pure B"), count)
    ]
    overlaps = []
    for training in train_options:
        test = WITNESS_TRADITIONS.keys() - set(training)
        overlap = shared_traditions(training, test)
        overlaps.append(overlap)
        print(f"Training {training}: shared traditions {sorted(overlap)}")
    assert overlaps == [{"A"}, {"B"}, {"A", "B"}]
    # Positive control: the checker permits a split of genuinely disjoint pure
    # witnesses when the linking mixed witness is excluded.
    assert shared_traditions(("pure A",), ("pure B",)) == set()
    print("[PASS] All whole-witness splits of the mixed fixture leak a lineage")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true", help="Run the fixture checks only.")
    args = parser.parse_args()
    if not args.offline:
        check_crossref()
    check_fixture()
