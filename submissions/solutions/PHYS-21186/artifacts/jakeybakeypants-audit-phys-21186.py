#!/usr/bin/env python3
"""Verify exact axial equivalence and distinct rotating-loop losses."""

import argparse
from fractions import Fraction
import json
from urllib.request import Request, urlopen


REFERENCES = {
    "10.1016/j.physb.2016.01.007": "modelling of vector hysteresis at macromagnetic scale",
    "10.1016/j.jmmm.2021.168372": "numerical simulations of vector hysteresis processes",
}
AXIAL = (((1, 0), Fraction(1)), ((0, 1), Fraction(1)))
DIAGONAL = (((1, 1), Fraction(1, 2)), ((1, -1), Fraction(1, 2)))


def check_references():
    for doi, expected in REFERENCES.items():
        doi_url = f"https://doi.org/{doi}"
        request = Request(
            f"https://api.openalex.org/works/{doi_url}",
            headers={"User-Agent": "UnsolvedScience-PHYS-21186/1.0"},
        )
        with urlopen(request, timeout=20) as response:
            record = json.load(response)
        title = record["title"]
        if record["doi"].casefold() != doi_url or not title.casefold().startswith(expected):
            raise ValueError(f"Unexpected OpenAlex record for {doi}: {title}")
        print(f"OpenAlex {doi}: {title}")


def dot(left, right):
    return sum(a * b for a, b in zip(left, right))


def relay_state(previous, signal):
    if signal >= 1:
        return 1
    if signal <= -1:
        return -1
    return previous


def run_path(model, path, initial):
    """Follow line segments and integrate H.dM at the relay switching points."""
    states = initial
    work = Fraction(0)
    magnetization_history = []
    for start, end in zip(path, path[1:]):
        updates = []
        for (direction, weight), previous in zip(model, states):
            projection = dot(direction, end)
            updated = relay_state(previous, projection)
            if updated != previous:
                # A linear segment crosses the threshold of the eventual
                # state at a unique point. H.dot(direction) is ±1 there.
                assert updated * dot(direction, start) < 1 <= updated * projection
                work += weight * updated * (updated - previous)
            updates.append(updated)
        states = tuple(updates)
        magnetization_history.append(tuple(
            sum(weight * direction[axis] * state for (direction, weight), state in zip(model, states))
            for axis in (0, 1)
        ))
    return states, magnetization_history, work


def check_axial_calibration():
    # On x histories the two diagonal relay inputs are equal. On y histories
    # they are negatives and their states remain negatives by odd symmetry.
    # In each case the transverse magnetization cancels for the whole path.
    levels = (0, Fraction(3, 2), Fraction(1, 2), -2, -Fraction(1, 2), 1, 0, -1, 2, 0)
    for axis in (0, 1):
        path = tuple((level, 0) if axis == 0 else (0, level) for level in levels)
        _, axial_history, axial_work = run_path(AXIAL, path, (0, 0))
        _, diagonal_history, diagonal_work = run_path(DIAGONAL, path, (0, 0))
        assert axial_history == diagonal_history
        assert axial_work == diagonal_work
    print("Both ensembles agree on the two axial calibration histories.")


def check_rotating_holdout():
    q = Fraction(3, 4)
    square = ((q, q), (-q, q), (-q, -q), (q, -q), (q, q))
    measured = []
    for model in (AXIAL, DIAGONAL):
        # Run a warm-up cycle from the common demagnetized preparation.
        steady, _, _ = run_path(model, ((0, 0), *square), (0, 0))
        final, _, work = run_path(model, square, steady)
        assert final == steady
        measured.append(work)
    assert measured == [0, 4]
    print(f"Periodic square-loop work: axial={measured[0]}, diagonal={measured[1]}.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true", help="Run the exact checks only.")
    args = parser.parse_args()
    if not args.offline:
        check_references()
    check_axial_calibration()
    check_rotating_holdout()


if __name__ == "__main__":
    main()
