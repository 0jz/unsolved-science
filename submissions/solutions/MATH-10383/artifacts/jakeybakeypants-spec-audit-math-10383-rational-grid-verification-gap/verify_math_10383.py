from fractions import Fraction
from math import isqrt


def sqrt2_diagonal_below(n, epsilon):
    # Compare n*sqrt(2) with the midpoint between adjacent integers.
    floor_value = isqrt(2 * n * n)
    nearest = floor_value + int(8 * n * n > (2 * floor_value + 1) ** 2)
    # Expand n*(n*sqrt(2) - nearest)**2 as constant - coefficient*sqrt(2).
    constant = n * (2 * n * n + nearest * nearest)
    coefficient = 2 * n * n * nearest
    left = constant * epsilon.denominator - epsilon.numerator
    right = coefficient * epsilon.denominator
    return left < 0 or left * left < 2 * right * right


def main():
    first_n, last_n = 1024, 2048
    epsilon = Fraction(1, 32768)
    grid = {Fraction(p, q) for q in range(1, 33) for p in range(q + 1)}
    rational_passes = 0
    for alpha in grid:
        q = alpha.denominator
        n = ((first_n + q - 1) // q) * q
        assert first_n <= n <= last_n
        assert (n * alpha).denominator == 1
        rational_passes += len(grid)  # The alpha factor is zero for every beta.

    # Shifting sqrt(2) by 1 preserves the distance of its integer multiples to integers.
    irrational_hits = sum(sqrt2_diagonal_below(n, epsilon)
                          for n in range(first_n, last_n + 1))
    assert rational_passes == len(grid) ** 2
    assert irrational_hits == 0
    assert sqrt2_diagonal_below(5741, epsilon)
    print(f'Exact threshold: n*||n*alpha||*||n*beta|| < {epsilon}')
    print(f'Rational grid pairs with a witness in [{first_n}, {last_n}]: '
          f'{rational_passes}/{len(grid) ** 2}')
    print(f'Witnesses for alpha = beta = sqrt(2) - 1 in the same window: '
          f'{irrational_hits}/{last_n - first_n + 1}')
    print('The same irrational pair has a witness at n = 5741, outside the window.')


if __name__ == '__main__':
    main()
