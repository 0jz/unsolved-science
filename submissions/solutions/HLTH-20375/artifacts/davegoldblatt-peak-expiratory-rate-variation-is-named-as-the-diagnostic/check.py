"""Compute fractional falls and the verdict of the synthetic threshold rule."""
from fractions import Fraction

cases = [(600, 510), (600, 570), (600, 540), (650, 540)]
result = [Fraction(initial - after, initial) for initial, after in cases]
assert result == [Fraction(3, 20), Fraction(1, 20), Fraction(1, 10), Fraction(11, 65)]
assert [drop >= Fraction(3, 25) for drop in result] == [True, False, False, True]
print(result)
