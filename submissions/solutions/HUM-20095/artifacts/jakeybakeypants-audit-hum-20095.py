#!/usr/bin/env python3
"""Check whether a single corrected reading can identify an Ortis issue."""

import argparse
from collections import Counter, defaultdict
from fractions import Fraction
import json
from urllib.request import Request, urlopen

DOI = "10.54103/2499-6637/32701"

# The six witnesses whose states are explicit in Tanzi Imbri, p. 16 n. 25.
# The fourth 1798 witness is outside this conservative arithmetic fixture.
PAGE_74 = (
    ("1798", False),
    ("1798", False),
    ("1798", True),
    ("1799A", False),
    ("1799A", True),
    ("1799A", True),
)


def check_openalex():
    request = Request(
        f"https://api.openalex.org/works/https://doi.org/{DOI}",
        headers={"Accept": "application/json"},
    )
    with urlopen(request, timeout=20) as response:
        article = json.load(response)
    if (
        article["doi"].lower() != f"https://doi.org/{DOI}"
        or "breve nota sulla storia editoriale" not in article["display_name"].casefold()
    ):
        raise ValueError("OpenAlex returned an unexpected article record")
    print(f"OpenAlex DOI and title confirmed for {DOI}")


def check_page_states():
    # True means this copy has the correction of the repeated word on p. 74.
    labels_by_state = defaultdict(Counter)
    for issue, corrected in PAGE_74:
        labels_by_state[corrected][issue] += 1
    issues = {"1798", "1799A"}
    assert all(set(labels_by_state[state]) == issues for state in (True, False))

    # A rule using one observed state can predict only one issue for that
    # state. A state-wise majority choice attains this ceiling.
    correct_at_most = sum(max(counts.values()) for counts in labels_by_state.values())
    ceiling = Fraction(correct_at_most, len(PAGE_74))
    assert ceiling == Fraction(2, 3)
    print(f"[PASS] The page-74 correction alone has an accuracy ceiling of {ceiling} on these six copies")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true", help="Check the documented states only.")
    args = parser.parse_args()
    if not args.offline:
        check_openalex()
    check_page_states()
