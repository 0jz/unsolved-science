"""Independently enumerate the first nine orders via set growth and exact cover."""
import csv
from itertools import combinations
from pathlib import Path

DIRECTIONS = {(1, 0), (-1, 0), (0, 1), (0, -1), (1, -1), (-1, 1)}


def around(cell):
    x, y = cell
    return {(x + dx, y + dy) for dx, dy in DIRECTIONS}


def normalize(cells):
    ox, oy = min(cells)
    return frozenset((x - ox, y - oy) for x, y in cells)


def grow(shapes):
    return {normalize(cells | {cell}) for cells in shapes
            for cell in set.union(*(around(c) for c in cells)) - cells}


def hole_free(cells):
    xmin = min(x for x, _ in cells) - 1
    xmax = max(x for x, _ in cells) + 1
    ymin = min(y for _, y in cells) - 1
    ymax = max(y for _, y in cells) + 1
    outside = {(xmin, ymin)}
    queue = [(xmin, ymin)]
    for cell in queue:
        for x, y in around(cell) - cells - outside:
            if xmin <= x <= xmax and ymin <= y <= ymax:
                point = (x, y)
                outside.add(point)
                queue.append(point)
    return len(outside) + len(cells) == (xmax - xmin + 1) * (ymax - ymin + 1)


def tile_kind(points):
    """Return B for a straight triple or L/R for triangular orientations."""
    a, b, c = sorted(points)
    if b in around(a) and c in around(b) and all(
        a[i] + c[i] == 2 * b[i] for i in (0, 1)
    ):
        return 'B'
    if b in around(a) and c in around(a) and c in around(b):
        return 'L' if a[0] == b[0] else 'R'
    return None


def tilings(cells):
    tiles = {frozenset(trio) for trio in combinations(cells, 3) if tile_kind(trio)}

    def cover(remaining):
        if not remaining:
            yield frozenset()
            return
        pivot = min(remaining)
        for tile in tiles:
            if pivot in tile and tile <= remaining:
                for continuation in cover(remaining - tile):
                    yield continuation | {tile}

    return set(cover(cells))


def check_flip_types(six_cell_tilings):
    # Distinct exact covers of the same six cells cannot share a tile.
    for a, b in combinations(six_cell_tilings, 2):
        before, after = [sorted(tile_kind(t) for t in tiling) for tiling in (a, b)]
        stone_bone_move = before == after and before in (['B', 'L'], ['B', 'R'])
        stone_pair_move = sorted([before, after]) == [['B', 'B'], ['L', 'R']]
        assert stone_bone_move or stone_pair_move


def components(all_tilings):
    count = 0
    unseen = all_tilings.copy()
    while unseen:
        count += 1
        queue = [unseen.pop()]
        for tiling in queue:
            additions = {other for other in unseen if len(tiling - other) == 2}
            queue.extend(additions)
            unseen.difference_update(additions)
    return count


def crosscheck():
    with Path(__file__).with_name('trihex_counts.csv').open(newline='') as source:
        expected = list(csv.reader(source))[1:10]
    shapes = {frozenset({(0, 0)})}
    for n in range(1, 10):
        assert len(shapes) == int(expected[n - 1][1])
        if n % 3 == 0:
            no_holes = tileable = multiple = disconnected = disconnected_with_holes = max_tilings = 0
            for cells in shapes:
                simple = hole_free(cells)
                no_holes += simple
                all_tilings = tilings(cells)
                if n == 6:
                    check_flip_types(all_tilings)
                if not all_tilings:
                    continue
                component_count = components(all_tilings)
                if simple:
                    tileable += 1
                    multiple += len(all_tilings) > 1
                    disconnected += component_count > 1
                    max_tilings = max(max_tilings, len(all_tilings))
                else:
                    disconnected_with_holes += component_count > 1
            computed = (no_holes, tileable, multiple, disconnected, disconnected_with_holes, max_tilings)
            assert computed == tuple(map(int, expected[n - 1][2:]))
            print(n, computed, flush=True)
        if n < 9:
            shapes = grow(shapes)


def check_holed_witness():
    cells = frozenset({(-2, 1), (-1, -1), (-1, 0), (-1, 1), (0, -1),
                       (0, 1), (1, -1), (1, 0), (2, -1)})
    assert not hole_free(cells)
    all_tilings = tilings(cells)
    assert len(all_tilings) == 2 and components(all_tilings) == 2
    first, second = all_tilings
    assert not first & second
    for h in range(1, 4):
        extension = cells | {(x, -1) for x in range(3, 3 + 3 * h)}
        forced = frozenset(frozenset({(x, -1), (x + 1, -1), (x + 2, -1)})
                           for x in range(3, 3 + 3 * h, 3))
        assert not hole_free(extension)
        assert tilings(extension) == {t | forced for t in all_tilings}
        assert components(tilings(extension)) == 2
    print('Verified the nine-cell holed obstruction and three forced-tail extensions.')


if __name__ == '__main__':
    check_holed_witness()
    crosscheck()
