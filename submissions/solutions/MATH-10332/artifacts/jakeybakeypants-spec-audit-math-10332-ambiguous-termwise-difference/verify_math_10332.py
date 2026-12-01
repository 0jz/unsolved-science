from collections import Counter
from itertools import combinations
from math import comb


def peak(differences):
    return max(Counter(differences).values())


def main():
    n = 8
    universe = set(range(1, 2 * n + 1))
    lower = tuple(range(1, n + 1))
    upper = tuple(range(n + 1, 2 * n + 1))
    increasing = peak(a - b for a, b in zip(lower, upper, strict=True))
    decreasing = peak(a - b for a, b in zip(lower, reversed(upper), strict=True))
    assert increasing == n and decreasing == 1

    # Swapping the parts negates the differences and preserves the peak.
    partitions = 0
    all_pairs_optimum = n
    for rest in combinations(range(2, 2 * n + 1), n - 1):
        left = (1, *rest)
        right = universe.difference(left)
        all_pairs_optimum = min(all_pairs_optimum, peak(a - b for a in left for b in right))
        partitions += 1

    difference_count = 4 * n - 2
    lower_bound = (n * n + difference_count - 1) // difference_count
    assert partitions == comb(2 * n - 1, n - 1) == 6435
    assert all_pairs_optimum >= lower_bound == 3
    print(f'n = {n}, fixed partition, increasing-order pairing peak = {increasing}')
    print(f'n = {n}, same partition, reverse-order pairing peak = {decreasing}')
    print(f'Exact optimum with free pairing = {decreasing}')
    print(f'Exact all-pairs optimum across {partitions} partitions up to swapping = {all_pairs_optimum}')
    print(f'All-pairs lower bound = ceil({n*n}/{difference_count}) = {lower_bound}')


if __name__ == '__main__':
    main()
