#!/usr/bin/env python3
"""Same one-step damage histogram and all-time mean, different persistence."""

import argparse
from collections import Counter
from fractions import Fraction
import json
from urllib.request import Request, urlopen


REFERENCES = {
    "10.1007/s11424-017-6117-5": "dynamical criticality",
    "10.1209/0295-5075/1/2/001": "random networks of automata",
}


def check_references():
    for doi, expected in REFERENCES.items():
        doi_url = f"https://doi.org/{doi}"
        request = Request(
            f"https://api.openalex.org/works/{doi_url}",
            headers={"User-Agent": "UnsolvedScience-PHYS-21115/1.0"},
        )
        with urlopen(request, timeout=20) as response:
            record = json.load(response)
        title = record["title"]
        if record["doi"].casefold() != doi_url or not title.casefold().startswith(expected):
            raise ValueError(f"Unexpected OpenAlex record for {doi}: {title}")
        print(f"OpenAlex {doi}: {title}")


def damage_histograms(parent, horizons):
    """Count single-seed Hamming damage over all equally likely seed locations."""
    size = len(parent)
    ancestor = tuple(range(size))
    for _ in range(horizons):
        ancestor = tuple(ancestor[node] for node in parent)
        counts = Counter(ancestor)
        # Each of the n outputs inherits one initial bit, so the sum of
        # single-seed damages is exactly n at every time and on any state.
        assert sum(counts.values()) == size
        yield Counter(counts[seed] for seed in range(size))


def check_pair(size):
    half = size // 2
    # One self-loop with a chain, versus an independent cycle of size n/2
    # together with a shorter self-rooted chain.
    long_chain = (0, *range(size - 1))
    cycle_and_chain = (half - 1, *range(half - 1), half, *range(half, size - 1))
    hist_long = list(damage_histograms(long_chain, 2 * size))
    hist_split = list(damage_histograms(cycle_and_chain, 2 * size))
    one_step = {0: 1, 1: size - 2, 2: 1}
    assert hist_long[0] == hist_split[0] == one_step
    for left, right in zip(hist_long, hist_split):
        for histogram in (left, right):
            assert sum(histogram.values()) == size
            assert sum(damage * frequency for damage, frequency in histogram.items()) == size
    for horizon in range(size - 1, 2 * size):
        assert hist_long[horizon] == {0: size - 1, size: 1}
        assert hist_split[horizon] == {0: half - 1, 1: half, half: 1}
    print(f"n={size}: long-time extinction probabilities "
          f"{Fraction(size - 1, size)} and {Fraction(half - 1, size)}.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true", help="Run the exact checks only.")
    args = parser.parse_args()
    if not args.offline:
        check_references()
    for size in (4, 8, 32, 128):
        check_pair(size)


if __name__ == "__main__":
    main()
