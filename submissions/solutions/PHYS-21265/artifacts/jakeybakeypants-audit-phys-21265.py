#!/usr/bin/env python3
"""Exactly compare two spectral controls with different episode durations."""

import argparse
from collections import Counter
from fractions import Fraction
import json
from urllib.request import Request, urlopen


REFERENCES = {
    "10.1016/j.jemets.2025.100022": "open questions in atmospheric turbulence",
    "10.1175/jas-d-21-0053.1": "the detection, genesis, and modeling",
}
PERIOD = 12


def check_references():
    for doi, expected in REFERENCES.items():
        doi_url = f"https://doi.org/{doi}"
        request = Request(
            f"https://api.openalex.org/works/{doi_url}",
            headers={"User-Agent": "UnsolvedScience-PHYS-21265/1.0"},
        )
        with urlopen(request, timeout=20) as response:
            record = json.load(response)
        title = record["title"]
        if record["doi"].casefold() != doi_url or not title.casefold().startswith(expected):
            raise ValueError(f"Unexpected OpenAlex record for {doi}: {title}")
        print(f"OpenAlex {doi}: {title}")


def pair_counts(high, lag):
    return Counter((phase in high, (phase + lag) % PERIOD in high) for phase in range(PERIOD))


def episode_lengths(high):
    lengths = []
    for start in range(PERIOD):
        if start in high and (start - 1) % PERIOD not in high:
            length = 1
            while (start + length) % PERIOD in high:
                length += 1
            lengths.append(length)
    return sorted(lengths)


def check_counterexample():
    with_a_long_episode = {0, 1, 2, 5, 9}
    without = {0, 1, 3, 4, 8}
    assert len(with_a_long_episode) == len(without) == 5
    for lag in range(PERIOD):
        assert pair_counts(with_a_long_episode, lag) == pair_counts(without, lag)
    # The common pair laws imply equal covariance and therefore equal
    # spectral power without computing any floating-point Fourier transforms.
    assert episode_lengths(with_a_long_episode) == [1, 1, 3]
    assert episode_lengths(without) == [1, 2, 2]
    triple_probs = [
        Fraction(sum(
            all((start + offset) % PERIOD in record for offset in range(3))
            for start in range(PERIOD)
        ), PERIOD)
        for record in (with_a_long_episode, without)
    ]
    assert triple_probs == [Fraction(1, 12), 0]
    print("Every lagged pair law is equal. Episode lengths: [1,1,3] versus [1,2,2].")
    print(f"Three-sample exceedance probabilities: {triple_probs[0]} versus {triple_probs[1]}.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true", help="Run the exact checks only.")
    args = parser.parse_args()
    if not args.offline:
        check_references()
    check_counterexample()


if __name__ == "__main__":
    main()
