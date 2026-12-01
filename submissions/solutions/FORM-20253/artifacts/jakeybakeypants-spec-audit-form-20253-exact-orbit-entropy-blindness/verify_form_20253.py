from fractions import Fraction as Q
from itertools import product


def tent(x):
    return 2 * min(x, 1 - x)


def decreasing(x):
    if x <= Q(1, 2):
        return Q(4, 5)
    if x >= Q(7, 10):
        return Q(2, 5)
    return Q(4, 5) - 2 * (x - Q(1, 2))


a, b = Q(2, 5), Q(4, 5)
x = y = a
max_difference = Q(0)
for k in range(1000):
    x, y = tent(x), decreasing(y)
    assert x == y == (b if k % 2 == 0 else a)
    max_difference = max(max_difference, abs(x - y))
print(f'1000 exact transitions: maximum difference = {max_difference}; the common period-two orbit repeats forever')

# On these neighborhoods each second iterate is affine, so the
# exact difference quotients are the local return-map derivatives.
h = Q(1, 1000)
f_multiplier = (tent(tent(a + h)) - tent(tent(a))) / h
g_multiplier = (decreasing(decreasing(a + h)) - decreasing(decreasing(a))) / h
assert (f_multiplier, g_multiplier) == (-4, 0)
print(f'Period-two multipliers: tent = {f_multiplier}; decreasing = {g_multiplier}')

# The two inverse branches of tent squared used here have images
# [0, 1/4] and [1/2, 3/4]. A first differing symbol guarantees
# separation by at least 1/4 at the corresponding even time.
n = 10
starts = set()
for word in product((0, 1), repeat=n):
    z = Q(1, 3)
    for bit in reversed(word):
        z = (z + 2 * bit) / 4
    starts.add(z)
    x = z
    for bit in word:
        lo = Q(bit, 2)
        assert lo <= x <= lo + Q(1, 4)
        x = tent(tent(x))
    assert x == Q(1, 3)
assert len(starts) == 2 ** n

# Every iterate of the decreasing map is monotone. For sorted starts,
# the sum of adjacent image gaps at each time telescopes to at most 1.
# Each adjacent pair in a separated set must contribute at least eps
# at some time, yielding (size - 1) * eps <= number of observations.
eps = Q(1, 4)
observations = 2 * n
upper = int(1 + observations / eps)
assert len(starts) > upper
print(f'At {observations} observation times and separation >= {eps}: tent has at least {len(starts)} separated starts; decreasing map has at most {upper}')
print('The construction works for every word length: entropy is at least log(2)/2 for tent and zero for the decreasing map.')
