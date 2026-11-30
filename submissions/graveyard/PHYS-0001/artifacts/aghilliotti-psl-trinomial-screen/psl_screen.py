#!/usr/bin/env python3
"""Exact rate and light-kernel screens for finite normalized 3+3 2BGA codes."""

import argparse
import itertools
import json


def psl2_table(p):
    def canonical(x):
        return min(x, tuple(-v % p for v in x))

    def mul(x, y):
        a, b, c, d = x
        e, f, g, h = y
        return canonical(((a * e + b * g) % p, (a * f + b * h) % p,
                          (c * e + d * g) % p, (c * f + d * h) % p))

    one = canonical((1, 0, 0, 1))
    matrices = itertools.product(range(p), repeat=4)
    representatives = {canonical((a, b, c, d)) for a, b, c, d in matrices
                       if (a * d - b * c) % p == 1}
    group = [one, *sorted(representatives - {one})]
    position = {x: i for i, x in enumerate(group)}
    return [[position[mul(x, y)] for y in group] for x in group]


def echelon(rows):
    pivots = {}
    for row in rows:
        while row:
            lead = row.bit_length() - 1
            if lead not in pivots:
                pivots[lead] = row
                break
            row ^= pivots[lead]
    return pivots


def kernel_basis_weights(pivots, size):
    order = sorted(pivots.items())
    for free in range(size):
        if free in pivots:
            continue
        vector = 1 << free
        for col, row in order:
            if (vector & row).bit_count() % 2:
                vector |= 1 << col
        yield vector.bit_count()


def representations(table):
    size = len(table)
    inv = [row.index(0) for row in table]
    conjugates = [[table[table[g][a]][inv[g]] for a in range(size)] for g in range(size)]
    seen = set()
    for pair in itertools.combinations(range(1, size), 2):
        if pair in seen:
            continue
        yield pair
        terms = (0, *pair)
        for identity, choice in enumerate(terms):
            a = table[terms[(identity + 1) % 3]][inv[choice]]
            b = table[terms[(identity + 2) % 3]][inv[choice]]
            for conjugate in conjugates:
                seen.add(tuple(sorted((conjugate[a], conjugate[b]))))
    assert len(seen) == (size - 1) * (size - 2) // 2


def regular_matrix(table, choice, left):
    size = len(table)
    rows = [1 << i for i in range(size)]
    cols = rows.copy()
    for col in range(size):
        for a in choice:
            row = table[a][col] if left else table[col][a]
            rows[row] |= 1 << col
            cols[col] |= 1 << row
    return rows, cols


def connected(table, left, right):
    queue = [0]
    seen = {0}
    for g in queue:
        for point in (table[left[0]][g], table[left[1]][g], table[g][right[0]], table[g][right[1]]):
            if point not in seen:
                seen.add(point)
                queue.append(point)
    return len(queue) == len(table)


def search(table, distance):
    size = len(table)
    min_k = (3 * size + 9) // 10
    tested, rank_qualified = 0, 0
    candidates = []
    for pair in representations(table):
        tested += 1
        rows, cols = regular_matrix(table, pair, True)
        pivots = echelon(rows)
        if 2 * (size - len(pivots)) < min_k:
            continue
        rank_qualified += 1
        dual = echelon(cols)
        assert len(dual) == len(pivots)
        large = sum(w >= distance for q in (pivots, dual) for w in kernel_basis_weights(q, size))
        if large < min_k:
            continue
        right = regular_matrix(table, pair, False)
        candidates.append((pair, (rows, cols), right))

    qualified = []
    for a, (ar, ac), _ in candidates:
        for b, _, (br, bc) in candidates:
            rx = len(echelon(x | (y << size) for x, y in zip(ar, br)))
            rz = len(echelon(x | (y << size) for x, y in zip(bc, ac)))
            k = 2 * size - rx - rz
            if k >= min_k:
                qualified.append({"a": a, "b": b, "k": k, "connected": connected(table, a, b)})
    return {"n": 2 * size, "min_k": min_k, "min_distance_target": distance,
            "normalized_trinomials": (size - 1) * (size - 2) // 2,
            "block_representatives": tested, "block_rank_qualified": rank_qualified,
            "block_light_kernel_qualified": len(candidates), "tested_pairs": len(candidates) ** 2,
            "pairs_passing_both_screens": qualified}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--primes", nargs="+", type=int, default=[7, 11, 13])
    args = parser.parse_args()
    results = {}
    for p in args.primes:
        if p < 3 or any(p % d == 0 for d in range(2, int(p ** 0.5) + 1)):
            parser.error("each field size must be an odd prime")
        table = psl2_table(p)
        assert len(table) == p * (p ** 2 - 1) // 2
        # With target 1, the light-kernel screen removes no matrices.
        # Targets 3 and 5 give the stated strict distances for rate-qualified pairs.
        results[f"PSL(2,{p})"] = [search(table, target) for target in (1, 3, 5)]
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
