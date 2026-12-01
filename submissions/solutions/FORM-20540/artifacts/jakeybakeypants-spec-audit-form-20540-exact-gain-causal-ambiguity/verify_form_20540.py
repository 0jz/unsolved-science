from fractions import Fraction

N = 100


def passes(count):
    return (1,) * count + (0,) * (N - count)


treated = passes(80)
control = passes(60)
assignment = (1,) * N + (0,) * N
observed = tuple(zip(assignment, treated + control))


def causal_effect(treated_without, control_with):
    y0 = passes(treated_without) + control
    y1 = treated + passes(control_with)
    reconstructed = tuple((a, b if a else c) for a, b, c in zip(assignment, y1, y0))
    assert reconstructed == observed
    return Fraction(sum(y1) - sum(y0), len(assignment))


observed_gap = Fraction(sum(treated) - sum(control), N)
benefit = causal_effect(60, 80)
harm = causal_effect(100, 40)
minimum = causal_effect(N, 0)
maximum = causal_effect(0, N)
assert observed_gap == benefit == -harm == Fraction(1, 5)
assert (minimum, maximum) == (Fraction(-2, 5), Fraction(3, 5))
print(f'Identical observed records in all four worlds: {len(observed)} students')
print(f'Exact observed pass-rate gap (80/100 vs 60/100): {100 * observed_gap} percentage points')
print(f'Actual average causal effect in benefit world: {100 * benefit} percentage points')
print(f'Actual average causal effect in harm world: {100 * harm} percentage points')
print(f'Sharp lower and upper causal bounds: {100 * minimum}, {100 * maximum} percentage points')
print('Both bounds are attained by setting missing binary outcomes to opposite extremes.')