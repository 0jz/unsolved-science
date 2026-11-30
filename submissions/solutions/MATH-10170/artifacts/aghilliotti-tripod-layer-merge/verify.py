"""Independently check a packing by the coordinate criterion and literal occupied cells."""

from itertools import combinations
from pathlib import Path
import argparse


def verify(points, n):
    if len(set(points)) != len(points):
        raise ValueError("duplicate centers")
    for p in points:
        if len(p) != 3 or any(x < 0 or x >= n for x in p):
            raise ValueError(f"center outside {n}^3: {p}")
    for a, b in combinations(points, 2):
        differences = [x - y for x, y in zip(a, b)]
        equal = differences.count(0)
        if equal >= 2 or (equal == 1 and min(differences) < 0 < max(differences)):
            raise ValueError(f"incompatible centers: {a}, {b}")

    occupied = {}
    for center in points:
        for axis in range(3):
            for distance in range(n):
                voxel = tuple(x + (distance if k == axis else 0) for k, x in enumerate(center))
                if voxel in occupied and occupied[voxel] != center:
                    raise ValueError(f"overlapping occupied cell: {voxel}")
                occupied[voxel] = center
    expected = len(points) * (3 * n - 2)
    if len(occupied) != expected:
        raise ValueError(f"incorrect occupied-cell count: {len(occupied)} != {expected}")
    return len(points), expected


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("witness", type=Path)
    parser.add_argument("--expected", type=int)
    args = parser.parse_args()
    data = [tuple(map(int, row.split())) for row in args.witness.read_text().splitlines() if row.strip()]
    count, cells = verify(data, args.n)
    if args.expected is not None and count != args.expected:
        raise SystemExit(f"expected {args.expected}, got {count}")
    print(f"n={args.n}: {count} disjoint tripods, {cells} distinct occupied cells")
