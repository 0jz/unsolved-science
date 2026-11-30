#!/usr/bin/env python3
"""Verify pooled versus within-student adjusted slopes on exact data."""

import argparse
from fractions import Fraction
from itertools import product
import json
from urllib.request import Request, urlopen

DOI = "10.1016/j.learninstruc.2005.07.014"
TITLE = "Progress and open problems in educational emotion research"


def check_source():
    request = Request(
        f"https://api.openalex.org/works/https://doi.org/{DOI}",
        headers={"User-Agent": "UnsolvedScience-SpecAudit-SOC-20001/1.0"},
    )
    with urlopen(request, timeout=20) as response:
        work = json.load(response)
    assert work["doi"].casefold() == f"https://doi.org/{DOI}"
    assert work["title"].casefold() == TITLE.casefold()
    print(f"OpenAlex: {work['doi']} | {work['title']}")


def center(rows):
    columns = tuple(zip(*rows, strict=True))
    means = tuple(Fraction(sum(column), len(column)) for column in columns)
    return [
        tuple(value - mean for value, mean in zip(row, means, strict=True))
        for row in rows
    ]


def inner(first, second):
    return sum(x * y for x, y in zip(first, second, strict=True))


def emotion_coefficient(rows):
    """Emotion slope in a regression of follow-up on emotion and prior score."""
    emotion, prior, follow_up = zip(*center(rows), strict=True)
    ee, ep, pp = inner(emotion, emotion), inner(emotion, prior), inner(prior, prior)
    ey, py = inner(emotion, follow_up), inner(prior, follow_up)
    return (ey * pp - py * ep) / (ee * pp - ep**2)


def verify_witness():
    # Each student's stable trait is a. Each block has independent offsets u,v.
    # Columns hold initial emotion, prior performance, and follow-up performance.
    students = [
        [(2 * a + u, a + v, 2 * a - u) for u, v in product((-1, 1), repeat=2)]
        for a in (-1, 1)
    ]
    pooled = emotion_coefficient([row for student in students for row in student])
    within = emotion_coefficient([row for student in students for row in center(student)])
    assert pooled == Fraction(1, 3)
    assert within == -1
    print(f"Prior-adjusted emotion slope: pooled {pooled}, within-student {within}.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true", help="Run exact checks only")
    args = parser.parse_args()
    if not args.offline:
        check_source()
    verify_witness()


if __name__ == "__main__":
    main()
