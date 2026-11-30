"""Reproduce a ten-qubit Page curve and certify independent-partner overlap bounds."""
from fractions import Fraction as F
from math import comb, log


def page_entropy(a, b):
    """Average von Neumann entropy in nats for a complex Haar pure state."""
    m, n = sorted((a, b))
    return sum((F(1, i) for i in range(n + 1, m * n + 1)), F(0)) - F(m - 1, 2 * n)


def qubit_integral(n):
    """Independent integration of the unordered one-eigenvalue density for 2 x n."""
    norm = F(0)
    entropy = F(0)
    for j in range(n - 1):
        base = (-1) ** j * comb(n - 2, j)
        for shift, multiplier in enumerate((1, -4, 4)):
            power = n - 2 + j + shift
            coefficient = base * multiplier
            norm += F(coefficient, power + 1)
            entropy += F(2 * coefficient, (power + 2) ** 2)
    return entropy / norm


def log_unit(value, terms=20):
    """Enclose log(value) for 1 <= value <= 2 by its atanh series."""
    assert 1 <= value <= 2
    z = (value - 1) / (value + 1)
    partial = 2 * sum(z ** (2 * i + 1) / (2 * i + 1) for i in range(terms))
    tail = 2 * z ** (2 * terms + 1) / ((2 * terms + 1) * (1 - z * z))
    return partial, partial + tail


LOG_TWO = log_unit(F(2))


def log_interval(value):
    """Enclose the natural logarithm of a rational argument at least one."""
    assert value >= 1
    shifts = 0
    while value > 2:
        value /= 2
        shifts += 1
    low, high = log_unit(value)
    return low + shifts * LOG_TWO[0], high + shifts * LOG_TWO[1]


def entropy_ceiling(f):
    """Enclose the upper bound on conditional entropy (nats) at Bell overlap f."""
    a, b = log_interval(1 / f)
    c, d = log_interval(3 / (1 - f))
    return f * a + (1 - f) * c - LOG_TWO[1], f * b + (1 - f) * d - LOG_TWO[0]


def main():
    for n in range(2, 17):
        assert qubit_integral(n) == page_entropy(2, n)
    assert qubit_integral(2) == F(1, 3)
    curve = [page_entropy(2 ** k, 2 ** (10 - k)) for k in range(11)]
    assert curve[0] == curve[-1] == 0 and curve == curve[::-1]
    assert all(curve[k] < curve[k + 1] for k in range(5))
    # Each bracket encloses the crossing of the decreasing entropy ceiling.
    brackets = [(661, 662), (449, 450), (347, 348), (297, 298), (273, 274)]
    print("emitted  mean S(R) [bits]  mean S(R)-S(RB) [bits]  mean overlap ceiling")
    for k, (lo, hi) in enumerate(brackets, start=5):
        drop = curve[k] - curve[k + 1]
        assert entropy_ceiling(F(lo, 1000))[0] > drop
        assert entropy_ceiling(F(hi, 1000))[1] < drop
        print(f"{k:7}  {float(curve[k]) / log(2):16.6f}  "
              f"{float(drop) / log(2):23.6f}  < {hi / 1000:.3f}")


if __name__ == "__main__":
    main()
