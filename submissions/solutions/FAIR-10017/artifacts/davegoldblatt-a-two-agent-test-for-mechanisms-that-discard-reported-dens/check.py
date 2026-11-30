from fractions import Fraction as F


def value_bounds(p, b, d, low):
    # X and B are disjoint initial pieces. The deviating agent gets at least d of B.
    assert p > 0 and b > 0 and p + b <= 1
    assert 0 < d <= b and 0 < low <= 1
    high = (1 - (1 - b) * low) / b
    assert high * b + low * (1 - b) == 1
    truthful = low * p
    deviation_lower = high * d
    return truthful, deviation_lower, deviation_lower - truthful


half = F(1, 2)
quarter = F(1, 4)
assert value_bounds(half, half, quarter, F(1, 5)) == (F(1, 10), F(9, 20), F(7, 20))
for k in range(1, 30):
    low = F(k, 30)
    gain_lower = value_bounds(half, half, quarter, low)[2]
    assert gain_lower == (2 - 3 * low) / 4
    assert (gain_lower > 0) == (low < F(2, 3))

d = F(1, 100)
threshold = d / (half * half + (1 - half) * d)
assert threshold == F(2, 51)
assert value_bounds(half, half, d, F(1, 51))[2] == F(1, 100)
assert value_bounds(half, half, d, threshold)[2] == 0
assert value_bounds(half, half, d, F(3, 51))[2] == -F(1, 100)
assert value_bounds(quarter, F(1, 3), F(1, 30), F(3, 19))[2] == F(1, 20)
