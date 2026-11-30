"""Exact cover reduction for super edge-magic square-triangle books."""

import argparse
from itertools import combinations, permutations
import json
from urllib.request import urlopen

DOI = "10.1155/ijmm/5582258"


def crossref_check():
    with urlopen(f"https://api.crossref.org/works/{DOI}", timeout=20) as response:
        work = json.load(response)["message"]
    title = work["title"][0]
    assert work["DOI"].lower() == DOI
    assert title.lower().startswith("a partial solution to an open problem on super edge")
    print("Crossref verified:", title)


def admissible_spines(alpha, beta):
    a = alpha + 3
    k = alpha + beta - 1
    n = k + a
    m = 2 * k + a
    for start in range(3, a + 1):
        correction = a * (2 * start - a - 3)
        quotient, remainder = divmod(correction, 2 * k)
        if remainder:
            continue
        spine_sum = k + 2 * start - 2 + quotient
        if not start <= spine_sum < start + m:
            continue
        for u, v in combinations(range(1, n + 1), 2):
            if u + v == spine_sum:
                yield start, u, v


def exact_cover(columns, rows, squares, triangles):
    if not columns:
        return [] if squares == triangles == 0 else None
    choices = {column: [] for column in columns}
    for page, mask in rows:
        if mask <= columns and (squares if len(page) == 2 else triangles):
            for column in mask:
                choices[column].append((page, mask))
    options = min(choices.values(), key=len)
    for page, mask in options:
        result = exact_cover(
            columns - mask, rows, squares - (len(page) == 2), triangles - (len(page) == 1)
        )
        if result is not None:
            return [page, *result]
    return None


def edge_sums(u, v, page):
    path = (u, *page, v)
    return [left + right for left, right in zip(path, path[1:])]


def solve(alpha, beta):
    n = 2 + 2 * alpha + beta
    m = 1 + 3 * alpha + 2 * beta
    for start, u, v in admissible_spines(alpha, beta):
        labels = set(range(1, n + 1)) - {u, v}
        sums = set(range(start, start + m)) - {u + v}
        columns = {("label", x) for x in labels} | {("sum", s) for s in sums}
        rows = []
        for length in (1, 2):
            for page in permutations(sorted(labels), length):
                weights = set(edge_sums(u, v, page))
                if len(weights) == length + 1 and weights <= sums:
                    rows.append((page, {("label", x) for x in page}
                                 | {("sum", s) for s in weights}))
        cover = exact_cover(columns, rows, alpha, beta)
        if cover is not None:
            assert sorted([u, v] + [x for page in cover for x in page]) == list(range(1, n + 1))
            weights = [u + v] + [s for page in cover for s in edge_sums(u, v, page)]
            assert sorted(weights) == list(range(start, start + m))
            return u, v, start, cover
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true")
    args = parser.parse_args()
    if not args.offline:
        crossref_check()
    for alpha, beta in [(1, 1), (1, 2), (2, 1), (3, 1)]:
        certificate = solve(alpha, beta)
        assert certificate is not None
        print(alpha, beta, certificate)
    assert solve(1, 3) is None
    for alpha in range(1, 50, 2):
        upper = (alpha**2 + alpha + 2) // 2
        assert not list(admissible_spines(alpha, upper + 1))
        assert not list(admissible_spines(alpha, 2 * upper + 1))
    for alpha in range(3, 40, 4):
        for beta in range(2, 12, 2):
            assert not list(admissible_spines(alpha, beta))
    print("[PASS] Exact cover witnesses, odd-square page bound, and parity obstruction")


if __name__ == "__main__":
    main()
