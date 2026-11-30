#!/usr/bin/env python3
"""Reproduce the PHYS-21081 committor audit with Python 3.12's standard library."""

import argparse
from fractions import Fraction
from itertools import product
import json
import re
from urllib.parse import quote
from urllib.request import Request, urlopen


REFERENCES = {
    "10.1021/acs.chemrev.5b00744": (
        "Crystal Nucleation in Liquids: Open Questions and Future Challenges "
        "in Molecular Dynamics Simulations"
    ),
    "10.1063/5.0010074": "Identification of a multi-dimensional reaction coordinate",
}
A, X, Y, B = range(4)
SIZE_BINS = ((A,), (X, Y), (B,))


def normalized(text):
    return " ".join(re.findall(r"[a-z0-9]+", text.casefold()))


def check_references():
    for doi, expected_title in REFERENCES.items():
        request = Request(
            "https://api.crossref.org/works/" + quote(doi, safe="/"),
            headers={"User-Agent": "UnsolvedScience-PHYS-21081/1.0"},
        )
        with urlopen(request, timeout=20) as response:
            record = json.load(response)["message"]
        title = record["title"][0]
        if record["DOI"].casefold() != doi or not normalized(title).startswith(
            normalized(expected_title)
        ):
            raise ValueError(f"Unexpected Crossref record for {doi}: {title}")
        print(f"Crossref {doi}: {title}")


def chain(a_to_x, a_to_y):
    """Return a symmetric, irreducible chain with a uniform stationary law."""
    hold = Fraction(9, 10)
    zero = Fraction(0)
    return (
        (hold, a_to_x, a_to_y, zero),
        (a_to_x, hold, zero, a_to_y),
        (a_to_y, zero, hold, a_to_x),
        (zero, a_to_y, a_to_x, hold),
    )


def verify_chain(transition):
    for source in range(4):
        assert sum(transition[source]) == 1
        for target in range(4):
            assert transition[source][target] >= 0
            assert transition[source][target] == transition[target][source]
    for first, second in product((X, Y), (A, B)):
        assert transition[first][second] > 0


def pooled_one_step(transition):
    return tuple(
        tuple(
            sum(transition[i][j] for i, j in product(source, target)) / len(source)
            for target in SIZE_BINS
        )
        for source in SIZE_BINS
    )


def committors(transition):
    # From X or Y, the first non-hold move enters A or B.
    values = (Fraction(0), *(
        transition[i][B] / (transition[i][A] + transition[i][B]) for i in (X, Y)
    ), Fraction(1))
    for i in (X, Y):
        assert values[i] == sum(p * q for p, q in zip(transition[i], values))
    return values[X], values[Y]


def paired_shot_mean(committor):
    half = Fraction(1, 2)
    probabilities = {0: 1 - committor, 1: committor}
    return sum(
        probabilities[first] * probabilities[second] * (first - half) * (second - half)
        for first, second in product(probabilities, repeat=2)
    )


def check_counterexample():
    half = Fraction(1, 2)
    homogeneous = chain(Fraction(1, 20), Fraction(1, 20))
    heterogeneous = chain(Fraction(9, 100), Fraction(1, 100))
    for transition in (homogeneous, heterogeneous):
        verify_chain(transition)

    # The uniform stationary law gives equal size-bin masses (1/4, 1/2, 1/4).
    # Their pooled one-step transition tables also agree.
    assert pooled_one_step(homogeneous) == pooled_one_step(heterogeneous)
    for label, transition, expected, expected_mse in (
        ("homogeneous", homogeneous, (half, half), Fraction(0)),
        ("heterogeneous", heterogeneous, (Fraction(1, 10), Fraction(9, 10)),
         Fraction(4, 25)),
    ):
        values = committors(transition)
        mean = sum(values) / len(values)
        mse = sum((q - half) ** 2 for q in values) / len(values)
        paired = sum(paired_shot_mean(q) for q in values) / len(values)
        assert values == expected
        assert mean == half
        assert paired == mse == expected_mse
        print(f"{label}: q = ({values[0]}, {values[1]}), mean = {mean}, "
              f"mean squared deviation = {mse}, paired-shot expectation = {paired}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true", help="Run the exact checks only.")
    args = parser.parse_args()
    if not args.offline:
        check_references()
    check_counterexample()


if __name__ == "__main__":
    main()
