from fractions import Fraction
from math import isqrt

cutoff = 256
ulam = []
ways = [0] * (cutoff + 1)
for n in range(1, cutoff + 1):
    if n in (1, 2) or ways[n] == 1:
        for a in ulam:
            if a + n <= cutoff:
                ways[a + n] += 1
        ulam.append(n)

prefix = set(ulam)
for n in range(3, cutoff + 1):
    representations = sum(a in prefix and n - a in prefix for a in range(1, (n + 1) // 2))
    assert (n in prefix) == (representations == 1)

count = len(prefix)
print(f'Exact Ulam count through {cutoff}: {count}; density ratio: {Fraction(count, cutoff)}')
print('Three infinite set extensions share this exact prefix; they are not alternative Ulam sequences.')

n = cutoff ** 4
square_count = count + isqrt(n) - isqrt(cutoff)
even_count = count + n // 2 - cutoff // 2
assert Fraction(square_count, n) < Fraction(1, 2 * isqrt(n)) + Fraction(1, isqrt(n))
assert abs(Fraction(even_count, n) - Fraction(1, 2)) <= Fraction(cutoff, n)
print(f'Squares-only tail: A({n})/{n} = {Fraction(square_count, n)}; limit = 0 by the square-root count formula.')
print(f'Evens-only tail: A({n})/{n} = {Fraction(even_count, n)}; limit = 1/2 by the even count formula.')

start, total = cutoff, count
for i in range(4):
    end = start * start
    if i % 2 == 0:
        total += end - start
        target = Fraction(1)
    else:
        total += end // 2 - start // 2
        target = Fraction(1, 2)
    ratio = Fraction(total, end)
    error = abs(ratio - target)
    assert error <= Fraction(start, end)
    print(f'Alternating tail: A({end})/{end} = {ratio}; distance from {target} = {error} <= 1/{start}')
    start = end
print('The endpoint error bound tends to zero. Every even integer above the cutoff is included, so liminf = 1/2 and limsup = 1. Lower density is positive, but natural density does not exist.')
