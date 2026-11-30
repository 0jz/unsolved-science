#!/usr/bin/env python3
"""Screen regular two-generated abelian 3+3 CSS codes using exact GF(2) arithmetic."""

import argparse
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, product
import json
from math import isqrt
from pathlib import Path


def remainder(vector, basis):
    while vector:
        pivot = basis.get(vector.bit_length() - 1)
        if pivot is None:
            break
        vector ^= pivot
    return vector


def echelon(rows):
    basis = {}
    for row in rows:
        row = remainder(row, basis)
        if row:
            basis[row.bit_length() - 1] = row
    return basis


class Group:
    def __init__(self, l, m):
        self.shape = (l, m)
        self.coordinates = list(product(range(l), range(m)))
        self.order = len(self.coordinates)
        self.add = [[((x + u) % l) * m + (y + v) % m for u, v in self.coordinates]
                    for x, y in self.coordinates]
        self.minus = [row.index(0) for row in self.add]

    def translates_to_first(self, support):
        return all(support <= tuple(sorted(self.add[self.minus[a]][b] for b in support))
                   for a in support)

    def block(self, support):
        return [sum(1 << shift[a] for a in support) for shift in self.add]

    def component_order(self, moves):
        queue = [0]
        seen = {0}
        for point in queue:
            for move in moves:
                neighbor = self.add[point][move]
                if neighbor not in seen:
                    seen.add(neighbor)
                    queue.append(neighbor)
        return len(queue)

    def checks(self, a, b):
        ar, br = self.block(a), self.block(b)
        at = self.block(tuple(self.minus[q] for q in a))
        bt = self.block(tuple(self.minus[q] for q in b))
        hx = [left | (right << self.order) for left, right in zip(ar, br)]
        hz = [left | (right << self.order) for left, right in zip(bt, at)]
        return hx, hz


def minimum_logical(hx, hz, n, cutoff):
    """Return a minimum Z logical through cutoff, if one exists."""
    columns = [sum(((row >> q) & 1) << j for j, row in enumerate(hx)) for q in range(n)]
    stabilizers = echelon(hz)
    tables = [{0: [0]}]
    for weight in range(1, cutoff + 1):
        lower, upper = weight // 2, (weight + 1) // 2
        if len(tables) <= upper:
            buckets = defaultdict(list)
            for support in combinations(range(n), upper):
                syndrome = 0
                for q in support:
                    syndrome ^= columns[q]
                buckets[syndrome].append(sum(1 << q for q in support))
            tables.append(buckets)
        for syndrome, first in tables[lower].items():
            second = tables[upper].get(syndrome, ())
            for u in first:
                for v in second:
                    if not (u & v) and remainder(u ^ v, stabilizers):
                        return weight, [q for q in range(n) if ((u ^ v) >> q) & 1]
    return None, None


def search(l, m, cutoff):
    group = Group(l, m)
    order = group.order
    threshold = (3 * order + 9) // 10
    blocks = {}
    block_count = 0
    for a, b in combinations(range(1, order), 2):
        support = (0, a, b)
        if not group.translates_to_first(support):
            continue
        block_count += 1
        rows = group.block(support)
        if 2 * (order - len(echelon(rows))) >= threshold:
            blocks[support] = rows

    rate_qualified = Counter()
    connected = Counter()
    witnesses = {}
    for (a, ar), (b, br) in combinations_with_replacement(blocks.items(), 2):
        rank_x = len(echelon(x | (z << order) for x, z in zip(ar, br)))
        k = 2 * (order - rank_x)
        if k < threshold:
            continue
        size = group.component_order(a + b)
        rate_qualified[size, k] += 1
        if size != order:
            continue
        hx, hz = group.checks(a, b)
        assert rank_x == len(echelon(hz))
        d, logical = minimum_logical(hx, hz, 2 * order, cutoff)
        key = (k, d if d is not None else cutoff + 1)
        connected[key] += 1
        if key not in witnesses:
            assert d is None or len(logical) == d
            if d is not None:
                logical_vector = sum(1 << q for q in logical)
                assert all((row & logical_vector).bit_count() % 2 == 0 for row in hx)
                assert remainder(logical_vector, echelon(hz))
            witnesses[key] = {"A": [group.coordinates[q] for q in a],
                              "B": [group.coordinates[q] for q in b], "logical_Z": logical}

    return {"n": 2 * order,
            "translation_classes": block_count,
            "rank_qualified_blocks": len(blocks),
            "rate_qualified_pairs": [{"component_order": s, "k": k, "count": count}
                                     for (s, k), count in sorted(rate_qualified.items())],
            "connected_pairs": [{"k": k, "distance": d if d <= cutoff else f">{cutoff}",
                                 "count": count, "witness": witnesses[k, d]}
                                for (k, d), count in sorted(connected.items())]}


def write_controls(directory):
    # Liang et al., Table 5, and Bravyi et al., Table 1, respectively.
    controls = [
        ("liang-bb62", (1, 31), ((0, 0), (0, 3), (0, 8)), ((0, 0), (0, 1), (0, 12))),
        ("bravyi-bb72", (6, 6), ((3, 0), (0, 1), (0, 2)), ((0, 3), (1, 0), (2, 0))),
    ]
    directory.mkdir(parents=True, exist_ok=True)
    for name, shape, a, b in controls:
        group = Group(*shape)
        a, b = (tuple(group.coordinates.index(q) for q in support) for support in (a, b))
        hx, hz = group.checks(a, b)
        n = 2 * group.order

        def dense(rows):
            return [[(row >> q) & 1 for q in range(n)] for row in rows]

        payload = {"name": name, "H_X": dense(hx), "H_Z": dense(hz),
                   "max_weight_limit": 6, "claimed_distance": 6}
        path = directory / f"{name}.json"
        path.write_text(json.dumps(payload, separators=(",", ":")) + "\n", encoding="utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-order", type=int, default=72)
    parser.add_argument("--cutoff", type=int, default=6)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--controls-dir", type=Path)
    args = parser.parse_args()
    report = {}
    for order in range(3, args.max_order + 1):
        for l in range(1, isqrt(order) + 1):
            if order % (l * l) == 0:
                m = order // l
                report[f"{l}x{m}"] = search(l, m, args.cutoff)
    result = {"max_order": args.max_order, "distance_cutoff": args.cutoff, "groups": report}
    text = json.dumps(result, indent=2) + "\n"
    if args.output:
        args.output.write_text(text, encoding="utf-8")
    else:
        print(text, end="")
    if args.controls_dir:
        write_controls(args.controls_dir)


if __name__ == "__main__":
    main()
