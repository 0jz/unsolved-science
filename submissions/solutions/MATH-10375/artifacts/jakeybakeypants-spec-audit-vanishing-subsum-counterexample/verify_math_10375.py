from fractions import Fraction
from itertools import combinations
from math import gcd, prod


def radical(value):
    value = abs(value)
    result = 1
    divisor = 2
    while divisor * divisor <= value:
        if value % divisor == 0:
            result *= divisor
            while value % divisor == 0:
                value //= divisor
        divisor += 1
    return result * value


def main():
    n = 4
    epsilon = 1
    exponent = 2 * n - 5 + epsilon
    print('Exact integer checks for a primitive zero-sum family:')
    for k in (8, 16, 32, 64, 128):
        terms = (1, -1, 2**k, -(2**k))
        height = max(map(abs, terms))
        rad = radical(prod(terms))
        proper_zero_subsets = [
            indices
            for size in range(1, n)
            for indices in combinations(range(n), size)
            if sum(terms[i] for i in indices) == 0
        ]
        ratio = Fraction(height, rad**exponent)
        assert all(terms) and sum(terms) == 0 and gcd(*terms) == 1
        assert rad == 2 and proper_zero_subsets == [(0, 1), (2, 3)]
        assert ratio == 2**(k - exponent)
        print(f'k={k:3d} sum={sum(terms)} gcd={gcd(*terms)} rad={rad} '
              f'height/rad^{exponent}={ratio} proper_zero_subsets={proper_zero_subsets}')
    print('For every integer k >= 1 the same family has radical 2 and height 2^k.')
    print('Thus for any fixed exponent E, height/rad^E = 2^(k-E) is unbounded.')
    print('The nonvanishing proper-subsum condition excludes every member of this family.')


if __name__ == '__main__':
    main()
