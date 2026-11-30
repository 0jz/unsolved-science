#!/usr/bin/env python3
"""Reconcile published totals and test teacher-level identifiability.

Table 1 supplies teacher counts, Table 3 supplies open and closed question
counts, and Table 4 supplies class-management counts for open questions.
The synthetic allocations below do not represent the observed teachers.
"""

import argparse
from fractions import Fraction
import json
from urllib.request import Request, urlopen

DOI = "10.1080/20004508.2021.1985247"

# A and B, respectively, from Tables 1, 3 and 4 of Svanes & Andersson-Bakken.
OPEN = (161, 201)
CLOSED = (181, 199)
MANAGEMENT = (68, 77)
TEACHERS = (5, 2)
REPORTED_PERCENT = (Fraction("23.6"), Fraction("26.1"))


def check_crossref():
    request = Request(
        f"https://api.crossref.org/works/{DOI}",
        headers={"Accept": "application/json"},
    )
    with urlopen(request, timeout=20) as response:
        record = json.load(response)["message"]
    title = record["title"][0].casefold().replace("’", "'")
    if (
        record["DOI"].lower() != DOI
        or record["type"] != "journal-article"
        or not title.startswith("teachers' use of open questions")
    ):
        raise ValueError("Crossref returned an unexpected article record")
    print(f"Crossref DOI and title confirmed for {DOI}")


def teacher_weighted_share(dataset, open_by_teacher, management_by_teacher):
    assert len(open_by_teacher) == len(management_by_teacher) == TEACHERS[dataset]
    assert sum(open_by_teacher) == OPEN[dataset]
    assert sum(management_by_teacher) == MANAGEMENT[dataset]
    shares = []
    for total, managed in zip(open_by_teacher, management_by_teacher, strict=True):
        assert total > 0 and 0 <= managed <= total
        shares.append(Fraction(managed, total))
    return sum(shares) / TEACHERS[dataset]


def check_math():
    for label, opened, closed, managed, reported in zip(
        "AB", OPEN, CLOSED, MANAGEMENT, REPORTED_PERCENT, strict=True
    ):
        percent_of_open = Fraction(100 * managed, opened)
        percent_of_all = Fraction(100 * managed, opened + closed)
        # Even after allowing nearest-tenth rounding, neither denominator fits.
        assert abs(percent_of_open - reported) > Fraction(1, 20)
        assert abs(percent_of_all - reported) > Fraction(1, 20)
        print(
            f"{label}: {float(percent_of_open):.1f}% of open questions, "
            f"{float(percent_of_all):.2f}% of all questions, "
            f"prose reports {float(reported):.1f}%"
        )

    a_exposure = (81, 20, 20, 20, 20)
    a_low = teacher_weighted_share(0, a_exposure, (68, 0, 0, 0, 0))
    a_high = teacher_weighted_share(0, a_exposure, (0, 17, 17, 17, 17))
    b = teacher_weighted_share(1, (161, 40), (61, 16))
    assert Fraction(MANAGEMENT[0], OPEN[0]) > Fraction(MANAGEMENT[1], OPEN[1])
    assert a_low < b < a_high
    print(f"Synthetic equal-teacher shares: A = {a_low} or {a_high}, B = {b}")
    print("[PASS] The published totals permit either teacher-weighted ordering")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true", help="Run the exact arithmetic only.")
    args = parser.parse_args()
    if not args.offline:
        check_crossref()
    check_math()
