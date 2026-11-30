"""Independently count proper segment crossings in integer witness files."""

from itertools import combinations
from pathlib import Path
import sys


def crossings(points):
    n = len(points)
    if len(set(points)) != n:
        raise ValueError("duplicate points")
    order = [[[False] * n for _ in range(n)] for _ in range(n)]
    for a, b, c in combinations(range(n), 3):
        x_a, y_a = points[a]
        x_b, y_b = points[b]
        x_c, y_c = points[c]
        determinant = x_a * (y_b - y_c) + x_b * (y_c - y_a) + x_c * (y_a - y_b)
        if not determinant:
            raise ValueError(f"collinear triple: {a + 1}, {b + 1}, {c + 1}")
        order[a][b][c] = determinant > 0

    total = 0
    for a, b, c, d in combinations(range(n), 4):
        abc = order[a][b][c]
        abd = order[a][b][d]
        acd = order[a][c][d]
        bcd = order[b][c][d]
        # One of ab/cd, ac/bd, ad/bc can intersect in a four-point set.
        total += (
            (abc != abd and acd != bcd)
            or (abc == acd and abd == bcd)
            or (abd != acd and abc != bcd)
        )
    return total


if __name__ == "__main__":
    for name in sys.argv[1:]:
        path = Path(name)
        pts = [tuple(map(int, line.split())) for line in path.read_text().splitlines()]
        print(path.name, len(pts), crossings(pts))
