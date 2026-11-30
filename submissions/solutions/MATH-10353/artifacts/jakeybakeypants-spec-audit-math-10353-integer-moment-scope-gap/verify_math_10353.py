from fractions import Fraction
from math import factorial, prod


def barnes_g_integer(n):
    return prod(factorial(j) for j in range(n - 1))


def integer_moment_constant(k):
    return Fraction(barnes_g_integer(k + 1) ** 2, barnes_g_integer(2 * k + 1))


def candidate_ratio(twice_k):
    # For k = n/2, cos(2*pi*k) = (-1)**n exactly.
    return Fraction(3 - (-1) ** twice_k, 2)


assert [integer_moment_constant(k) for k in (1, 2, 3)] == [
    Fraction(1), Fraction(1, 12), Fraction(1, 8640)
]
for k in (1, 2, 3):
    expected = integer_moment_constant(k)
    candidate = expected * candidate_ratio(2 * k)
    assert candidate == expected
    print(f'k={k}: target={expected}, alternative={candidate}')

# This ratio equals 1 at every integer because twice_k is even.
# At a half-integer the positive Barnes G constant cancels in the ratio.
ratio = candidate_ratio(1)
assert ratio == 2
print('Every positive integer k: alternative / target = 1 exactly.')
print(f'k=1/2: alternative / target = {ratio} exactly (100% relative error).')