"""Certify five survival-curve crossings by exact Taylor enclosures."""
from fractions import Fraction
from math import ceil, factorial


def scaled_survival_interval(n, t):
    """Enclose exp(nu*t) times the time-stationary minus Palm survival."""
    assert n >= 2 and n % 2 == 0 and t > 0
    nu = n + 3
    # Q = n(shift-I) + (uniform projection-I)/n. B = n²(nu I+Q-diag(f)).
    intensities = [2] * (n // 2) + [1] * (n // 2)
    diagonal = [n**2 * (nu - n - f) - n for f in intensities]
    assert min(diagonal) >= 0
    a, b = t.numerator, t.denominator
    denominator_step = b * n**2
    order = 2 * ceil(nu * t) + 32
    vector = [1] * n
    series_numerator = 0  # The signed constant term vanishes.
    for k in range(1, order + 1):
        total = sum(vector)
        vector = [a * (diagonal[i] * v + n**3 * vector[(i + 1) % n] + total)
                  for i, v in enumerate(vector)]
        signed = sum(vector[n // 2:]) - sum(vector[:n // 2])
        # Common denominator at order k is 3n (b n²)^k k!.
        series_numerator = denominator_step * k * series_numerator + signed
    partial = Fraction(series_numerator,
                       3 * n * denominator_step**order * factorial(order))
    x = nu * t
    ratio = x / (order + 2)
    assert ratio < 1
    tail = x**(order + 1) / (3 * factorial(order + 1) * (1 - ratio))
    return partial - tail, partial + tail


if __name__ == "__main__":
    for j in range(6):
        time = Fraction(2 * j + 1, 4)
        lower, upper = scaled_survival_interval(32, time)
        if j % 2 == 0:
            assert lower > 0
            sign = "positive"
        else:
            assert upper < 0
            sign = "negative"
        print(f"t={time}: {sign}")
    print("Certified at least five distinct crossings in the 32-state model.")
