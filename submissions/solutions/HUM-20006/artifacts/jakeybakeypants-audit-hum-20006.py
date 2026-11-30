#!/usr/bin/env python3
"""Check the information lost by pooling evidence across excavation phases."""

import argparse
from collections import Counter
from graphlib import TopologicalSorter
from itertools import permutations
import json
from urllib.request import Request, urlopen

DOI = "10.2422/2464-9201.202302_s08"

# Selected predecessor relationships in Michelini & Parra, section 2.2.
# Values are earlier contexts or events. This is not a full Harris matrix.
PREDECESSORS = {
    "US 30366": {"US 30376"},
    "US 30361": {"US 30366"},
    "US 30362": {"US 30361"},
    "US -30377": {"US 30366"},
}


def check_crossref():
    request = Request(
        f"https://api.crossref.org/works/{DOI}",
        headers={"Accept": "application/json"},
    )
    with urlopen(request, timeout=20) as response:
        record = json.load(response)["message"]
    if record["DOI"].lower() != DOI or "terrazza inferiore" not in record["title"][0].casefold():
        raise ValueError("Crossref returned an unexpected article record")
    print(f"Crossref DOI and title confirmed for {DOI}")


def check_phase_evidence():
    contexts = tuple(TopologicalSorter(PREDECESSORS).static_order())
    admissible = []
    for order in permutations(contexts):
        positions = {context: index for index, context in enumerate(order)}
        if all(
            positions[older] < positions[younger]
            for younger, predecessors in PREDECESSORS.items()
            for older in predecessors
        ):
            admissible.append(positions)
    assert admissible
    assert all(order["US 30366"] < order["US 30362"] for order in admissible)
    print(
        f"All {len(admissible)} orders permitted by the selected relations put "
        "the burnt-bone lens after the collapse."
    )

    # Abstract diagnostic classes in toy assemblages, not Entella finds or
    # archaeological rules. The first two entries belong to the earlier phase.
    cases = ("VVDDV", "DDVVV")
    assert Counter(cases[0]) == Counter(cases[1])
    first_phase = tuple(Counter(case[:2]) for case in cases)
    assert first_phase == (Counter({"V": 2}), Counter({"D": 2}))
    print("[PASS] The pooled evidence agrees while the earlier-phase evidence differs")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true", help="Run the exact fixture checks only.")
    args = parser.parse_args()
    if not args.offline:
        check_crossref()
    check_phase_evidence()
