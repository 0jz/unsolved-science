"""Exact integer realization of every edge-subdivided square cylinder."""

from itertools import combinations

DIRECTIONS = ((1, 0), (0, 1), (-1, 0), (0, -1))


def square_cylinder(layers):
    if layers < 1:
        raise ValueError("the cylinder requires at least one layer")
    disks = {}
    edges = set()

    def join(u, v):
        edges.add(frozenset((u, v)))

    for i in range(layers):
        unit = 10 ** (layers - 1 - i)
        for j, (x, y) in enumerate(DIRECTIONS):
            k = (j + 1) % 4
            xx, yy = DIRECTIONS[k]
            corner = ("v", i, j)
            side = ("h", i, j)
            disks[corner] = (200 * unit * x, 200 * unit * y, 100 * unit)
            disks[side] = (100 * unit * (x + xx), 100 * unit * (y + yy), 42 * unit)
            join(corner, side)
            join(("v", i, k), side)
            if i + 1 < layers:
                spoke = ("s", i, j)
                disks[spoke] = (65 * unit * x, 65 * unit * y, 36 * unit)
                join(corner, spoke)
                join(("v", i + 1, j), spoke)
    return disks, edges


def check(layers):
    disks, edges = square_cylinder(layers)
    assert len(disks) == 12 * layers - 4
    assert len(edges) == 16 * layers - 8
    for u, v in combinations(disks, 2):
        x, y, a = disks[u]
        xx, yy, b = disks[v]
        d2 = (x - xx) ** 2 + (y - yy) ** 2
        # The explicit model makes every intended edge a strict overlap.
        assert d2 != (a + b) ** 2, (u, v)
        assert (d2 < (a + b) ** 2) == (frozenset((u, v)) in edges), (u, v)
        assert d2 > max(a, b) ** 2, (u, v)
    return len(disks) * (len(disks) - 1) // 2


if __name__ == "__main__":
    comparisons = sum(check(layers) for layers in range(1, 13))
    print(f"{comparisons:,} unordered disk pairs checked exactly over 12 cylinders")
