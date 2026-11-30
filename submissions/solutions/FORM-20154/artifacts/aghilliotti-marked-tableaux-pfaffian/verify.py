"""Exact evaluation of the Pfaffian formula for Han's marked tableaux."""
from argparse import ArgumentParser
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import factorial


def pfaffian(matrix):
    """Fraction-free skew elimination on an integer matrix of even order."""
    order = len(matrix)
    if order == 0:
        return 1
    work = [row[:] for row in matrix]
    sign = previous = 1
    for first in range(0, order, 2):
        second = first + 1
        pivot_column = next((j for j in range(second, order) if work[first][j]), None)
        if pivot_column is None:
            return 0
        if pivot_column != second:
            work[second], work[pivot_column] = work[pivot_column], work[second]
            for row in work:
                row[second], row[pivot_column] = row[pivot_column], row[second]
            sign = -sign
        pivot = work[first][second]
        for i in range(second + 1, order):
            for j in range(i + 1, order):
                numerator = (
                    pivot * work[i][j]
                    - work[first][i] * work[second][j]
                    + work[first][j] * work[second][i]
                )
                work[i][j], remainder = divmod(numerator, previous)
                assert remainder == 0
                work[j][i] = -work[i][j]
        previous = pivot
    return sign * previous


def integers_from_evaluations(samples):
    """Power coefficients of the polynomial sampled at consecutive integers starting at 1."""
    differences = samples[:]
    newton_term = [1]
    coefficients = [Fraction(0) for _ in samples]
    for degree in range(len(samples)):
        weight = Fraction(differences[0], factorial(degree))
        for i, coefficient in enumerate(newton_term):
            coefficients[i] += weight * coefficient
        differences = [right - left for left, right in zip(differences, differences[1:])]
        updated = [0] * (len(newton_term) + 1)
        for i, coefficient in enumerate(newton_term):
            updated[i] -= (degree + 1) * coefficient
            updated[i + 1] += coefficient
        newton_term = updated
    assert all(coefficient.denominator == 1 for coefficient in coefficients)
    return [coefficient.numerator for coefficient in coefficients]


def marked_counts(limit):
    """Compute coefficients through limit without enumerating partitions."""
    if limit == 0:
        return [0]
    rows = limit + limit % 2
    sites = limit + rows
    shift = rows * (rows - 1) // 2
    scale = factorial(sites - 1)
    entries = list(combinations(range(rows), 2))
    pairs = list(combinations(range(sites), 2))
    column = [[a**i * (scale // factorial(a)) for i in range(rows)] for a in range(sites)]
    pair_entries = {
        (a, b): [column[a][i] * column[b][j] - column[b][i] * column[a][j]
                 for i, j in entries]
        for a, b in pairs
    }

    def pfaffian_upper(upper):
        matrix = [[0] * rows for _ in range(rows)]
        for value, (i, j) in zip(upper, entries):
            matrix[i][j] = value
            matrix[j][i] = -value
        return pfaffian(matrix)

    def evaluate(x):
        powers = [x**n for n in range(2 * sites - 1)]
        incident = [[0] * len(entries) for _ in range(sites)]
        full = [0] * len(entries)
        weighted = {}
        for a, b in pairs:
            weighted[a, b] = [value * powers[a + b] for value in pair_entries[a, b]]
            for i, value in enumerate(weighted[a, b]):
                full[i] += value
                incident[a][i] += value
                incident[b][i] += value
        all_sites = pfaffian_upper(full)
        missing = [pfaffian_upper([m - v for m, v in zip(full, row)]) for row in incident]
        value = sum(a * (a + 1) // 2 * (all_sites - missing[a]) for a in range(sites))
        for a, b in pairs:
            both_missing = pfaffian_upper([
                m - u - v + c
                for m, u, v, c in zip(full, incident[a], incident[b], weighted[a, b])
            ])
            value -= (b - a) * (all_sites - missing[a] - missing[b] + both_missing)
        quotient, remainder = divmod(value, x**shift)
        assert remainder == 0
        return quotient

    samples = [evaluate(x) for x in range(1, rows * limit + 2)]
    coefficients = integers_from_evaluations(samples)
    counts = [Fraction(factorial(n) * coefficients[n], scale**rows) for n in range(limit + 1)]
    assert all(count.denominator == 1 for count in counts)
    return [count.numerator for count in counts]


def partitions(n, largest):
    if n == 0:
        yield ()
    for first in range(1, min(n, largest) + 1):
        for rest in partitions(n - first, first):
            yield (first,) + rest


@cache
def standard_tableaux(shape):
    if not shape:
        return 1
    count = 0
    for i, row in enumerate(shape):
        if i == len(shape) - 1 or row > shape[i + 1]:
            smaller = shape[:i] + ((row - 1,) if row > 1 else ()) + shape[i + 1:]
            count += standard_tableaux(smaller)
    return count


def direct_marked_count(n):
    result = 0
    for shape in partitions(n, n):
        hooks = [row - column + sum(lower > column for lower in shape[i + 1:])
                 for i, row in enumerate(shape) for column in range(row)]
        result += standard_tableaux(shape) * sum(hooks)
    return result


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, default=10)
    args = parser.parse_args()
    if args.max_n < 0:
        parser.error("--max-n must be nonnegative")
    counts = marked_counts(args.max_n)
    assert counts == [direct_marked_count(n) for n in range(args.max_n + 1)]
    print(f"Pfaffian formula and direct hook counts with tableau corner recursion agree for n = 0,…,{args.max_n}.")
    print("Counts:", ", ".join(map(str, counts)))


if __name__ == "__main__":
    main()
