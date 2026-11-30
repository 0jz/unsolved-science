#!/usr/bin/env python3
"""Reproduce Catalan prefixoid ranking reversals and a surface-feature collision."""

import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
import json
from urllib.request import Request, urlopen

DOI = "10.22456/2238-8915.28349"

# Selected rows from Estopà's table headed "Prefixoids". Each row gives
# the count with repetition followed by the count without repetition.
COUNTS = {"agro": (77, 7), "radio": (55, 28), "foto": (47, 30)}

# Examples from Estopà's discussion of biblio and Figure 2. The glosses refer
# to the contribution of the initial element, rather than the full word.
EXAMPLES = (
    ("bibliodiversitat", "biblio", "book"),
    ("bibliopiscina", "biblio", "library"),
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
        or article["type"] != "journal-article"
        or not article["title"][0].casefold().startswith("neologisms at the boundaries")
    ):
        raise ValueError("Crossref returned an unexpected article record")
    print(f"Crossref DOI and title confirmed for {DOI}")


def check_examples():
    reversed_pairs = []
    for first, second in combinations(COUNTS, 2):
        first_with, first_without = COUNTS[first]
        second_with, second_without = COUNTS[second]
        if (first_with - second_with) * (first_without - second_without) < 0:
            reversed_pairs.append((first, second))
    assert len(reversed_pairs) == 3
    print(f"With/without repetition orders disagree on {len(reversed_pairs)} pairs")

    labels_by_prefix = defaultdict(Counter)
    for word, prefix, meaning in EXAMPLES:
        assert word.startswith(prefix)
        labels_by_prefix[prefix][meaning] += 1

    # A classifier using only the prefix makes one prediction per shared key.
    correct_at_most = sum(max(labels.values()) for labels in labels_by_prefix.values())
    ceiling = Fraction(correct_at_most, len(EXAMPLES))
    assert ceiling == Fraction(1, 2)
    print(f"[PASS] Prefix-only exact accuracy ceiling on this pair: {ceiling}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true", help="Run the source example checks only.")
    args = parser.parse_args()
    if not args.offline:
        check_crossref()
    check_examples()
