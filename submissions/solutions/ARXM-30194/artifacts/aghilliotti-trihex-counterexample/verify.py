"""Check the region, all complete tilings and all two-tile moves."""
from collections import Counter, defaultdict
from itertools import combinations
import json
from pathlib import Path

DIRECTIONS = ((1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1))
CORNERS = ((1, 1), (-1, 2), (-2, 1), (-1, -1), (1, -2), (2, -1))


def adjacent(a, b):
    dx = a[0] - b[0]
    dy = a[1] - b[1]
    return (dx, dy) in DIRECTIONS


def is_tile(triple):
    a, b, c = triple
    if adjacent(a, b) and adjacent(a, c) and adjacent(b, c):
        return True
    return adjacent(a, b) and adjacent(b, c) and all(
        a[i] + c[i] == 2 * b[i] for i in range(2)
    )


def connected(start, vertices, neighbors):
    visited = {start}
    queue = [start]
    for item in queue:
        for new in neighbors(item):
            if new in vertices and new not in visited:
                visited.add(new)
                queue.append(new)
    return visited == vertices


def check_shelling(region, order):
    assert len(order) == len(region) and set(order) == region
    placed = {order[0]}
    for x, y in order[1:]:
        occupied = [(x + dx, y + dy) in placed for dx, dy in DIRECTIONS]
        transitions = sum(
            occupied[i] != occupied[(i + 1) % 6] for i in range(6)
        )
        assert transitions == 2
        placed.add((x, y))


def check_region(region):
    def neighbors(p):
        return ((p[0]+dx, p[1]+dy) for dx, dy in DIRECTIONS)

    assert connected(min(region), region, neighbors)
    xs, ys = zip(*region)
    box = {
        (x, y)
        for x in range(min(xs) - 1, max(xs) + 2)
        for y in range(min(ys) - 1, max(ys) + 2)
    }
    exterior = box - region
    assert connected(min(exterior), exterior, neighbors)

    edges = Counter()
    for x, y in region:
        corners = [(3*x+u, 3*y+v) for u, v in CORNERS]
        for i, point in enumerate(corners):
            edges[tuple(sorted((point, corners[(i+1) % 6])))] += 1
    boundary = defaultdict(set)
    for (u, v), count in edges.items():
        assert count in (1, 2)
        if count == 1:
            boundary[u].add(v)
            boundary[v].add(u)
    assert all(len(neighbors) == 2 for neighbors in boundary.values())
    assert connected(min(boundary), set(boundary), boundary.__getitem__)
    return len(boundary)


def all_covers(region, placements):
    incident = defaultdict(list)
    for trimer in placements:
        for point in trimer:
            incident[point].append(trimer)

    def visit(uncovered, current):
        if not uncovered:
            yield frozenset(current)
            return
        options = min(
            (
                [t for t in incident[point] if uncovered.issuperset(t)]
                for point in sorted(uncovered)
            ),
            key=len,
        )
        for t in options:
            yield from visit(uncovered.difference(t), current + [t])

    return set(visit(region, []))


def main():
    data = json.loads(Path(__file__).with_name("witness.json").read_text())
    tilings = []
    for label in ("A", "B"):
        tiles = [tuple(sorted(map(tuple, t))) for t in data[label]]
        assert len(tiles) == 12 and all(len(set(t)) == 3 and is_tile(t) for t in tiles)
        assert len({p for t in tiles for p in t}) == 36
        tilings.append(frozenset(tiles))

    a, b = tilings
    region = {p for t in a for p in t}
    assert region == {p for t in b for p in t} and a != b
    check_shelling(region, list(map(tuple, data["shelling"])))
    boundary_length = check_region(region)
    placements = {t for t in combinations(sorted(region), 3) if is_tile(t)}
    assert len(placements) == 112

    # Any nontrivial two-tile flip replaces a pair by a different pair
    # with the same six cells. Exhaust these pairs in both witness tilings.
    for cover in tilings:
        for first, second in combinations(cover, 2):
            patch = set(first + second)
            assert {
                frozenset((t, tuple(sorted(patch.difference(t)))))
                for t in combinations(sorted(patch), 3)
                if t in placements and tuple(sorted(patch.difference(t))) in placements
            } == {frozenset((first, second))}

    # Independently confirm the complete classification of tilings.
    covers = all_covers(region, placements)
    assert covers == {a, b}
    print(f"{len(region)} cells, {boundary_length} boundary edges, {len(placements)} placements")
    print(f"{len(covers)} tilings, components [1, 1], {len(a - b)} tiles differ in each")


if __name__ == "__main__":
    main()
