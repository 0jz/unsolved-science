#!/usr/bin/env python3
"""Compare item-level and block-level permutation tails for word lists."""

import argparse
from fractions import Fraction
from itertools import permutations
import json
from urllib.request import Request, urlopen

DOI = "10.17613/9redn-de112"

# Hypothetical initial sound classes. Each contiguous triple in the second
# language shares a formative, so the second list's blocks move as units
# under the stated block-exchangeable null. No actual words are used.
FIRST_WORDLIST = ("p", "p", "p", "t", "t", "t")
SECOND_BLOCKS = (("p", "p", "p"), ("t", "t", "t"))


def check_openalex():
    request = Request(
        f"https://api.openalex.org/works/https://doi.org/{DOI}",
        headers={"Accept": "application/json"},
    )
    with urlopen(request, timeout=20) as response:
        record = json.load(response)
    if (
        record["doi"].lower() != f"https://doi.org/{DOI}"
        or "open problems in computational diversity linguistics" not in record["display_name"].casefold()
    ):
        raise ValueError("OpenAlex returned an unexpected record")
    print(f"OpenAlex DOI and title confirmed for {DOI}")


def flatten(blocks):
    return tuple(sound for block in blocks for sound in block)


def exact_tail(candidates):
    all_match = 0
    total = 0
    for candidate in candidates:
        all_match += candidate == FIRST_WORDLIST
        total += 1
    return Fraction(all_match, total)


def check_permutations():
    second_wordlist = flatten(SECOND_BLOCKS)
    assert second_wordlist == FIRST_WORDLIST
    # permutations counts every position assignment, including those whose
    # visible outputs match due to repeated sound classes.
    item_tail = exact_tail(permutations(second_wordlist))
    block_tail = exact_tail(map(flatten, permutations(SECOND_BLOCKS)))
    assert item_tail == Fraction(1, 20)
    assert block_tail == Fraction(1, 2)
    print(f"[PASS] All-match tail is {item_tail} for items and {block_tail} for blocks")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true", help="Run the exact synthetic fixture only.")
    args = parser.parse_args()
    if not args.offline:
        check_openalex()
    check_permutations()
