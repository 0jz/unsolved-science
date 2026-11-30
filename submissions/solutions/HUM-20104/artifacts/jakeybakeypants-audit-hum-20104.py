#!/usr/bin/env python3
"""Check the effect of particle composition on Sinhala postverbal proportions."""

import argparse
from fractions import Fraction
import json
from urllib.request import Request, urlopen

DOIS = (
    ("10.47772/ijriss.2025.909000744", "a critical overview on scrambling"),
    ("10.3765/plsa.v7i1.5223", "efficient marking of argument focus"),
)

# Yoshida (2022), Table 3. Rows give (preverbal, postverbal) occurrences.
POSITION_COUNTS = {
    "zero marking": (24, 173),
    "=yi": (15, 30),
    "tamai": (51, 4),
    "tamaa": (6, 0),
}


def check_crossref():
    for doi, title_prefix in DOIS:
        request = Request(
            f"https://api.crossref.org/works/{doi}",
            headers={"Accept": "application/json"},
        )
        with urlopen(request, timeout=20) as response:
            record = json.load(response)["message"]
        if (
            record["DOI"].lower() != doi
            or not record["title"][0].strip().casefold().startswith(title_prefix)
        ):
            raise ValueError(f"Crossref returned an unexpected article record for {doi}")
        print(f"Crossref DOI and title confirmed for {doi}")


def postverbal_share(*categories):
    preverbal = sum(POSITION_COUNTS[category][0] for category in categories)
    postverbal = sum(POSITION_COUNTS[category][1] for category in categories)
    return Fraction(postverbal, preverbal + postverbal)


def check_mixture():
    assert postverbal_share(*POSITION_COUNTS) == Fraction(207, 303)
    yi = postverbal_share("=yi")
    other = postverbal_share("tamai", "tamaa")
    pooled = postverbal_share("=yi", "tamai", "tamaa")
    assert yi == Fraction(2, 3) and other == Fraction(4, 61)
    assert pooled == Fraction(17, 53)
    assert other < pooled < Fraction(1, 2) < yi

    # Keep the within-group position shares fixed. Solve for the share of
    # =yi among marked tokens that makes the pooled postverbal share 1/2.
    threshold = (Fraction(1, 2) - other) / (yi - other)
    assert threshold == Fraction(159, 220)
    assert Fraction(45, 106) < threshold
    print(f"Postverbal shares: =yi {yi}, tamai/tamaa {other}, pooled {pooled}.")
    print(f"[PASS] The pooled majority flips when the =yi share exceeds {threshold} in this calculation.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true", help="Run the exact table checks only.")
    args = parser.parse_args()
    if not args.offline:
        check_crossref()
    check_mixture()
