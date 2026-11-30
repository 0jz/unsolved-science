import math

YEAR = 365.25
LONG_PERIOD = 730.5
SHORT_PERIOD = 240.0
PAIR_GAP = 120.0


def polarity(period, time, phase=0.0):
    return math.cos(math.tau * (time / period + phase)) > 0


def all_flip_fraction(period, starts, n=200_000):
    count = 0
    for i in range(n):
        phase = (i + 0.25) / n
        count += all(
            polarity(period, start, phase)
            != polarity(period, start + PAIR_GAP, phase)
            for start in starts
        )
    return count / n


agreement = [
    polarity(LONG_PERIOD, k * YEAR) == polarity(SHORT_PERIOD, k * YEAR)
    for k in range(13)
]
drift = YEAR / SHORT_PERIOD - 1.5
assert agreement == [True] * 12 + [False]
assert math.isclose(drift, 7 / 320, abs_tol=1e-12)

single_pair = PAIR_GAP / (LONG_PERIOD / 2)
annual_starts = (0.0, YEAR, 2 * YEAR)
quarter_period_starts = (0.0, LONG_PERIOD / 4)
assert math.isclose(all_flip_fraction(LONG_PERIOD, (0.0,)), single_pair, abs_tol=1e-5)
assert math.isclose(all_flip_fraction(LONG_PERIOD, annual_starts), single_pair, abs_tol=1e-5)
assert all_flip_fraction(LONG_PERIOD, quarter_period_starts) == 0.0
assert all_flip_fraction(SHORT_PERIOD, quarter_period_starts) == 1.0
print(agreement.index(False), drift, single_pair, single_pair ** 3)
print(all_flip_fraction(LONG_PERIOD, annual_starts))
print(all_flip_fraction(LONG_PERIOD, quarter_period_starts),
      all_flip_fraction(SHORT_PERIOD, quarter_period_starts))
