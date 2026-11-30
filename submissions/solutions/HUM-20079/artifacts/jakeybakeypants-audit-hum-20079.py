#!/usr/bin/env python3
"""Reproduce the synthetic HUM-20079 authorship likelihood bounds."""

import argparse
from fractions import Fraction
import json
from urllib.error import URLError
from urllib.request import Request, urlopen

DOI = "10.1163/1573384x-02704008"
TITLE_WORDS = "composer"


def verify_source():
    lookups = (
        ("Crossref", f"https://api.crossref.org/works/{DOI}"),
        ("OpenAlex", f"https://api.openalex.org/works/https://doi.org/{DOI}"),
    )
    errors = []
    for service, url in lookups:
        try:
            with urlopen(Request(url, headers={"User-Agent": "UnsolvedScience-HUM-20079/1.0"}), timeout=12) as response:
                record = json.load(response)
            if service == "Crossref":
                work = record["message"]
                identifier = work["DOI"]
                title = work["title"][0]
            else:
                identifier = record["doi"].removeprefix("https://doi.org/")
                title = record["display_name"]
            if identifier.casefold() != DOI or TITLE_WORDS not in title.casefold():
                raise ValueError("unexpected DOI or title")
        except (URLError, OSError, ValueError, KeyError, IndexError, TypeError, AttributeError) as error:
            errors.append(f"{service}: {error}")
            continue
        print(f"Verified source via {service}: {identifier} | {title}")
        return
    raise SystemExit("Live source lookup failed. " + " | ".join(errors))


def joint_counts(first_count, second_count, total):
    """Enumerate 2×2 tables with the specified positive marginal counts."""
    minimum = max(0, first_count + second_count - total)
    maximum = min(first_count, second_count)
    for both in range(minimum, maximum + 1):
        yield (both, first_count - both, second_count - both,
               total - first_count - second_count + both)


def exact_check():
    # Synthetic reference cohorts of eight texts per hypothesis.
    # Positive features are Hebrew composition and a Syriac Christian parallel.
    total = 8
    jewish_margin = 6
    christian_margin = 5
    jewish = tuple(joint_counts(jewish_margin, jewish_margin, total))
    christian = tuple(joint_counts(christian_margin, christian_margin, total))
    minimum = min(Fraction(j[0], c[0]) for j in jewish for c in christian)
    maximum = max(Fraction(j[0], c[0]) for j in jewish for c in christian)
    independent = Fraction(jewish_margin, christian_margin) ** 2
    if (minimum, maximum, independent) != (Fraction(4, 5), 3, Fraction(36, 25)):
        raise SystemExit("Exact dependence check failed.")
    print(f"Joint-count bounds, J: {jewish[0][0]}..{jewish[-1][0]}")
    print(f"Joint-count bounds, C: {christian[0][0]}..{christian[-1][0]}")
    print(f"Sharp likelihood-ratio bounds J/C: [{minimum}, {maximum}]")
    print(f"Marginal product under conditional independence: {independent}")
    print(f"Minimum witness, J={jewish[0]}, C={christian[-1]}")
    print(f"Maximum witness, J={jewish[-1]}, C={christian[0]}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true", help="Skip DOI lookup.")
    args = parser.parse_args()
    exact_check()
    if not args.offline:
        verify_source()


if __name__ == "__main__":
    main()
