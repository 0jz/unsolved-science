"""Verify the disjoint-clique construction for tree-wheel Ramsey bounds."""

import argparse
from functools import lru_cache
import json
from urllib.request import urlopen

DOI = "10.12962/j1829605x.v2i2.1371"


def openalex_check():
    with urlopen(f"https://api.openalex.org/works/https://doi.org/{DOI}", timeout=20) as response:
        work = json.load(response)
    assert work["doi"].lower() == f"https://doi.org/{DOI}"
    assert work["display_name"].lower().startswith("some known results and an open problem of tree")
    print("OpenAlex verified:", work["display_name"])


def has_wheel(parts, rim):
    h = rim // 2
    capacities = sorted(min(size, h) for size in parts)
    return sum(capacities[1:]) >= rim


def has_rim_by_search(capacities, rim):
    for first, size in enumerate(capacities):
        if size == 0:
            continue
        remaining = list(capacities)
        remaining[first] -= 1

        @lru_cache
        def extend(left, last, unused):
            if left == 0:
                return last != first
            for part, count in enumerate(unused):
                if part != last and count:
                    smaller = list(unused)
                    smaller[part] -= 1
                    if extend(left - 1, part, tuple(smaller)):
                        return True
            return False

        if extend(rim - 1, first, tuple(remaining)):
            return True
    return False


def partitions(total, cap):
    if total == 0:
        yield ()
    for first in range(min(total, cap), 0, -1):
        for rest in partitions(total - first, first):
            yield first, *rest


def formula(cap, rim):
    if rim % 2:
        return 3 * cap
    return max(2 * cap, cap + rim - 2)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true")
    args = parser.parse_args()
    if not args.offline:
        openalex_check()

    for total in range(1, 11):
        for parts in partitions(total, total):
            for rim in range(3, 9):
                brute = any(has_rim_by_search(parts[:i] + parts[i + 1:], rim)
                            for i in range(len(parts)))
                assert has_wheel(parts, rim) == brute, (parts, rim)

    for cap in range(2, 9):
        for rim in range(3, 2 * cap + 2):
            optimum = formula(cap, rim)
            assert any(not has_wheel(p, rim) for p in partitions(optimum, cap))
            assert all(has_wheel(p, rim) for p in partitions(optimum + 1, cap))
    print("[PASS] Independent cycle search agrees with the wheel criterion")
    print("[PASS] Exhaustive part sizes confirm the clique-construction maximum")


if __name__ == "__main__":
    main()
