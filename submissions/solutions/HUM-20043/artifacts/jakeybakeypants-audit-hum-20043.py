#!/usr/bin/env python3
"""Check the different information supplied by visible letters and metre."""

import argparse
import json
import unicodedata
from urllib.request import Request, urlopen

DOI = "10.22455/2500-4247-2021-6-1-370-381"
PAPYRUS_PREFIX = "ερκ"
READINGS = ("ἔρκος", "ἄρκος")


def check_crossref():
    request = Request(
        f"https://api.crossref.org/works/{DOI}",
        headers={"Accept": "application/json"},
    )
    with urlopen(request, timeout=20) as response:
        article = json.load(response)["message"]
    # Titles may be registered in Russian or English.
    if article["DOI"].lower() != DOI or article["type"] != "journal-article":
        raise ValueError("Crossref returned an unexpected article record")
    print(f"Crossref DOI confirmed for {DOI}. Registered title: {article['title'][0]}")


def base_letters(text):
    return "".join(
        character
        for character in unicodedata.normalize("NFD", text.lower())
        if not unicodedata.combining(character)
    )


def check_two_readings():
    spellings = tuple(map(base_letters, READINGS))
    assert spellings == ("ερκος", "αρκος")
    prefix_matches = tuple(
        reading for reading, spelling in zip(READINGS, spellings, strict=True)
        if spelling.startswith(PAPYRUS_PREFIX)
    )
    assert prefix_matches == ("ἔρκος",)
    print(f"Letters visible in P.Oxy. 2296 fr. 4 match {prefix_matches[0]} of the two candidates")

    # Both initial vowel nuclei are followed by ρ + κ. Syllable division
    # between the two consonants leaves the first syllable closed and heavy,
    # even when the vowel is short. The remainder of the spelling is fixed.
    for spelling in spellings:
        assert spelling[0] in {"ε", "α"}
        assert spelling[1:3] == "ρκ"
    assert spellings[0][1:] == spellings[1][1:]
    print("[PASS] Both readings have the same local syllable weight")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true", help="Check the two readings only.")
    args = parser.parse_args()
    if not args.offline:
        check_crossref()
    check_two_readings()
