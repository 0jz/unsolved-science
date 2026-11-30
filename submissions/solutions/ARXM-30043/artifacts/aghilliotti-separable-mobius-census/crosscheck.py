"""Direct poset checks independent of the normal-embedding census."""
import csv
from functools import lru_cache
from itertools import combinations, permutations
from math import comb, isqrt
from pathlib import Path


def standard(word):
    ranks = {x: i + 1 for i, x in enumerate(sorted(word))}
    return tuple(ranks[x] for x in word)


@lru_cache(maxsize=None)
def proper_patterns(top):
    result = set()
    for i in range(len(top)):
        if len(top) <= 1:
            break
        deletion = standard(top[:i] + top[i + 1:])
        if deletion not in result:
            result.add(deletion)
            result.update(proper_patterns(deletion))
    return frozenset(result)


def mobius_column(top):
    # Möbius inversion in the second sense: sum_{s <= t <= top} μ(t,top)=0
    # when s<top. Each distinct subpattern enters the sum exactly once.
    totals = dict.fromkeys(proper_patterns(top), 0)
    totals[top] = -1
    values = {}
    for pattern in sorted(totals, key=len, reverse=True):
        value = -totals[pattern]
        values[pattern] = value
        for bottom in proper_patterns(pattern):
            totals[bottom] += value
    return values


def wedge(n):
    return tuple(range(1, n + 1, 2)) + tuple(range(n - n % 2, 0, -2))


def from_file(string):
    return tuple(map(int, string.split(':')))


def check_census():
    path = Path(__file__).with_name('census.csv')
    with path.open(newline='') as data:
        census = {int(row['n']): row for row in csv.DictReader(data)}
    schroeder = [1]
    for rank in range(1, max(census)):
        schroeder.append(schroeder[-1] + sum(
            schroeder[k] * schroeder[rank - 1 - k] for k in range(rank)
        ))
    for n, row in census.items():
        assert int(row['separable_tops']) == schroeder[n - 1]
        direct = mobius_column(from_file(row['witness_upper']))
        assert direct[from_file(row['witness_lower'])] == int(row['max_mu'])
        if n > 6:
            continue
        all_values = []
        count = 0
        for top in permutations(range(1, n + 1)):
            if any(standard(candidate) in ((2, 4, 1, 3), (3, 1, 4, 2))
                   for candidate in combinations(top, 4)):
                continue
            count += 1
            all_values.extend(mobius_column(top).values())
        assert count == int(row['separable_tops'])
        assert max(all_values) == int(row['max_mu'])
        assert max(map(abs, all_values)) == int(row['max_abs_mu'])
    print('Direct poset recursion checked all n<=6 and every reported maximum witness.')
    return census


def check_independent_census(census):
    path = Path(__file__).with_name('incidence.csv')
    with path.open(newline='') as data:
        independent = {int(row['n']): row for row in csv.DictReader(data)}
    for n, row in independent.items():
        if n == 1:
            continue
        assert int(census[n]['separable_tops']) == int(row['upper_count'])
        assert int(census[n]['max_mu']) == int(row['signed_max'])
        assert int(census[n]['max_abs_mu']) == int(row['absolute_max'])
    print(f'Independent C++ incidence results agree through n={max(independent)}.')


def check_index():
    for n in range(3, 21):
        top = wedge(n)
        values = mobius_column(top)
        for m in range(1, n + 1):
            k, odd = divmod(n - m, 2)
            predicted = (-1)**odd * comb(n - 1 - k - odd, k)
            assert values[wedge(m)] == predicted
    for n in range(3, 101):
        selected = (5*n + 1 - isqrt(5*n*n + 4)) // 10
        assert comb(n - 1 - selected, selected) == max(
            comb(n - 1 - k, k) for k in range((n - 1) // 2 + 1)
        )
    top = wedge(14)
    values = mobius_column(top)
    assert values[wedge(6)] == 126 and values[wedge(8)] == 120 and values[top] == 1
    print('Checked wedge values through n=20, including μ(W6,W14)=126 and μ(W8,W14)=120.')


if __name__ == '__main__':
    check_independent_census(check_census())
    check_index()
