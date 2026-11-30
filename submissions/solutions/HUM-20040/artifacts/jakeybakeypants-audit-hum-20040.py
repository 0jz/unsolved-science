#!/usr/bin/env python3
"""Reproduce a lexical acceptance collision for a literary metaphor."""
import argparse
from collections import Counter
from fractions import Fraction
import json
import re
from urllib.request import urlopen

DOI = "10.59849/2664-5432.2025.2.39"
TITLE = "unsolved problems of literary translation"
SOURCE = "La lune a dévoré la mer."
REFERENCE = "The moon devoured the sea."
ROLE_SWAP = "The sea devoured the moon."


def tokens(sentence):
    return re.findall(r"[a-z]+", sentence.casefold())


def exact_check():
    # For these two controlled English fixtures, nouns at offsets 1 and 4
    # are the agent and patient. The expected roles are annotated from French.
    expected_roles = ("moon", "sea")
    reference = Counter(tokens(REFERENCE))
    print(f"French source: {SOURCE}")
    for candidate, expected_match in ((REFERENCE, True), (ROLE_SWAP, False)):
        words = tokens(candidate)
        overlap = sum((Counter(words) & reference).values())
        precision = Fraction(overlap, len(words))
        recall = Fraction(overlap, reference.total())
        roles = (words[1], words[4])
        matches_roles = roles == expected_roles
        if (overlap, len(words), reference.total(), precision, recall, matches_roles) != (
            5, 5, 5, 1, 1, expected_match
        ):
            raise AssertionError(f"Unexpected result for {candidate}")
        print(f"{candidate} overlap={overlap}/5; P={precision}; R={recall}; "
              f"agent/patient={roles}; roles preserved={matches_roles}")


def live_lookup():
    with urlopen(f"https://api.openalex.org/works/https://doi.org/{DOI}", timeout=15) as response:
        work = json.load(response)
    if work["doi"].casefold() != f"https://doi.org/{DOI}":
        raise ValueError("OpenAlex returned a different DOI")
    if work["display_name"].strip().casefold() != TITLE:
        raise ValueError("OpenAlex returned a different title")
    print(f"OpenAlex verified {DOI}: {work['display_name']}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true", help="skip the live OpenAlex lookup")
    args = parser.parse_args()
    exact_check()
    if not args.offline:
        try:
            live_lookup()
        except (OSError, ValueError, KeyError) as error:
            parser.exit(1, f"OpenAlex lookup failed: {error}\n")


if __name__ == "__main__":
    main()
