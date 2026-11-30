"""Exact identification bounds from Table 2 of doi:10.1159/000534845.

Run with Python 3.10 or later. Cell index = follicular + 2*BMI25 + 4*mild.
No patient-level records are used. All witness tables are hypothetical.
"""

from fractions import Fraction
from itertools import combinations, product

GROUPS = {"early": (142, (20, 76, 44)), "late": (143, (37, 96, 64))}

# In each stratum these two tables agree on all one- and two-feature counts.
# The first has fewer people with at least two features.
PAIR_WITNESSES = {
    "early": ((54, 6, 30, 8, 6, 0, 32, 6), (60, 0, 24, 14, 0, 6, 38, 0)),
    "late": ((0, 18, 61, 0, 29, 0, 16, 19), (18, 0, 43, 18, 11, 18, 34, 1)),
}


def count_mask(cells, mask):
    """Number of people with every feature in mask."""
    return sum(count for i, count in enumerate(cells) if i & mask == mask)


def threshold_count(cells, threshold):
    return sum(count for i, count in enumerate(cells) if i.bit_count() >= threshold)


def feasible_endpoints(n, margins):
    """Enumerate endpoints for the triple overlap at each feasible pair overlap."""
    a, b, c = margins
    ranges = [range(min(left, right) + 1) for left, right in combinations(margins, 2)]
    for ab, ac, bc in product(*ranges):
        lo = max(0, ab + ac - a, ab + bc - b, ac + bc - c)
        hi = min(ab, ac, bc, n - a - b - c + ab + ac + bc)
        if lo > hi:
            continue
        for abc in {lo, hi}:
            yield (n-a-b-c+ab+ac+bc-abc, a-ab-ac+abc, b-ab-bc+abc,
                   ab-abc, c-ac-bc+abc, ac-abc, bc-abc, abc)


def count_ranges(n, margins):
    limits = [[n + 1, -1] for _ in range(3)]
    for cells in feasible_endpoints(n, margins):
        for threshold, bounds in enumerate(limits, 1):
            count = threshold_count(cells, threshold)
            bounds[0] = min(bounds[0], count)
            bounds[1] = max(bounds[1], count)
    return limits


def small_exhaustive_check():
    """Check the endpoint method against every binary feature assignment for three people."""
    brute = {}
    for people in product(range(8), repeat=3):
        cells = tuple(people.count(i) for i in range(8))
        margins = tuple(count_mask(cells, m) for m in (1, 2, 4))
        counts = [threshold_count(cells, h) for h in (1, 2, 3)]
        brute.setdefault(margins, []).append(counts)
    for margins, rows in brute.items():
        assert count_ranges(3, margins) == [[min(col), max(col)] for col in zip(*rows)]


def main():
    small_exhaustive_check()
    limits = {name: count_ranges(n, margins) for name, (n, margins) in GROUPS.items()}
    assert limits == {"early": [[76, 140], [0, 64], [0, 20]],
                      "late": [[96, 143], [27, 98], [0, 37]]}
    for h, (early, late) in enumerate(zip(limits["early"], limits["late"]), 1):
        lo = Fraction(late[0], 143) - Fraction(early[1], 142)
        hi = Fraction(late[1], 143) - Fraction(early[0], 142)
        print(f"at least {h}: early {early}, late {late}, difference {lo} to {hi}")

    counts = {}
    for name, pair in PAIR_WITNESSES.items():
        n, margins = GROUPS[name]
        for table in pair:
            assert min(table) >= 0 and sum(table) == n
            assert tuple(count_mask(table, m) for m in (1, 2, 4)) == margins
        assert all(count_mask(pair[0], m) == count_mask(pair[1], m) for m in (3, 5, 6))
        counts[name] = [threshold_count(table, 2) for table in pair]
    negative = Fraction(counts["late"][0], 143) - Fraction(counts["early"][1], 142)
    positive = Fraction(counts["late"][1], 143) - Fraction(counts["early"][0], 142)
    assert negative < 0 < positive
    print(f"same pairwise margins: {negative} ({100*float(negative):+.2f} pp)"
          f" or {positive} ({100*float(positive):+.2f} pp)")


if __name__ == "__main__":
    main()
