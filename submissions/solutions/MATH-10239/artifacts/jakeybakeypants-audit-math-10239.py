"""Certify that minimum cycle bases can hide the Petersen graph's 8-cycles."""

import argparse
from collections import Counter
import json
from urllib.request import urlopen

DOI = "10.7151/dmgt.1926"
EDGES = (
    [(i, (i + 1) % 5) for i in range(5)]
    + [(5 + i, 5 + (i + 2) % 5) for i in range(5)]
    + [(i, 5 + i) for i in range(5)]
)


def crossref_check():
    with urlopen(f"https://api.crossref.org/works/{DOI}", timeout=20) as response:
        work = json.load(response)["message"]
    assert work["DOI"].lower() == DOI
    assert " ".join(work["title"][0].lower().split()) == "on q-power cycles in cubic graphs"
    print("Crossref verified:", work["title"][0])


def cycle_masks(adjacency):
    """Return all simple cycles, identifying their edge sets."""
    seen = set()

    def extend(start, last, visited, mask):
        for neighbor, edge in adjacency[last]:
            if neighbor == start and len(visited) >= 3:
                seen.add(mask | edge)
            elif neighbor > start and neighbor not in visited:
                extend(start, neighbor, visited | {neighbor}, mask | edge)

    for start in adjacency:
        extend(start, start, {start}, 0)
    return seen


def binary_rank(vectors):
    pivots = {}
    for vector in vectors:
        while vector:
            column = vector.bit_length() - 1
            if column not in pivots:
                pivots[column] = vector
                break
            vector ^= pivots[column]
    return len(pivots)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true")
    args = parser.parse_args()
    if not args.offline:
        crossref_check()

    adjacency = {v: [] for v in range(10)}
    assert len({frozenset(edge) for edge in EDGES}) == 15
    for i, (left, right) in enumerate(EDGES):
        assert left != right
        adjacency[left].append((right, 1 << i))
        adjacency[right].append((left, 1 << i))
    assert all(len(neighbors) == 3 for neighbors in adjacency.values())
    # The outer cycle is connected and every inner vertex has a spoke to it.
    masks = cycle_masks(adjacency)
    counts = Counter(mask.bit_count() for mask in masks)
    assert min(counts) == 5 and counts[5] == 12 and counts[8] == 15
    dimension = len(EDGES) - len(adjacency) + 1
    assert dimension == 6
    assert binary_rank(mask for mask in sorted(masks) if mask.bit_count() == 5) == dimension

    witness = [0, 1, 2, 3, 4, 9, 7, 5]
    assert len(set(witness)) == 8
    assert all(any(neighbor == v for neighbor, _ in adjacency[u])
               for u, v in zip(witness, witness[1:] + witness[:1]))
    print(f"[PASS] Girth 5, rank {dimension} from 5-cycles, and {counts[8]} distinct 8-cycles")
    print("Witness:", witness + witness[:1])


if __name__ == "__main__":
    main()
