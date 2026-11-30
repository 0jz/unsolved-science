#!/usr/bin/env python3
"""Exact synthetic verification fixture for PHYS-21330."""
import argparse
import json
from fractions import Fraction
from urllib.request import urlopen

DOI = '10.67837/2341'
TITLE = 'Open questions for systems ecology'


def verify_fixture():
    from itertools import combinations

    nodes = set(range(10))
    blocks = {
        (a + offset, b + offset)
        for offset in (0, 5)
        for a, b in combinations(range(4), 2)
        if (a, b) != (0, 1)
    }
    bridged = blocks | {(0, 4), (1, 4), (5, 9), (6, 9), (4, 9)}
    prism = (
        {tuple(sorted((offset + a, offset + (a + 1) % 5)))
         for offset in (0, 5) for a in range(5)}
        | {(a, a + 5) for a in range(5)}
    )

    def reachable(edges):
        seen = {0}
        pending = [0]
        while pending:
            node = pending.pop()
            neighbors = {b for a, b in edges if a == node}
            neighbors |= {a for a, b in edges if b == node}
            unseen = neighbors - seen
            seen.update(unseen)
            pending.extend(unseen)
        return seen

    survival = []
    for graph in (bridged, prism):
        assert len(graph) == 15 and reachable(graph) == nodes
        assert all(sum(node in edge for edge in graph) == 3 for node in nodes)
        survival.append(Fraction(sum(reachable(graph - {edge}) == nodes for edge in graph), 15))
    assert survival == [Fraction(14, 15), Fraction(1)]
    print("Same degree sequence; exact one-edge connectivity survival 14/15 versus 1.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true", help="Run only the exact fixture")
    args = parser.parse_args()
    verify_fixture()
    if not args.offline:
        try:
            with urlopen(f"https://api.openalex.org/works/https://doi.org/{DOI}", timeout=15) as response:
                work = json.load(response)
            if (work["doi"].casefold() != f"https://doi.org/{DOI}"
                    or work["display_name"].casefold() != TITLE.casefold()):
                raise ValueError("OpenAlex DOI or title mismatch")
            print(f"OpenAlex verified: {work['id']}")
        except (OSError, ValueError, KeyError, AttributeError) as error:
            parser.exit(1, f"Live OpenAlex verification failed: {error}\n")


if __name__ == "__main__":
    main()
