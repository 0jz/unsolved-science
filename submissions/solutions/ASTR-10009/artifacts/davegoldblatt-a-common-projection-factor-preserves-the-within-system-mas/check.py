from fractions import Fraction
from math import radians, sin


def gini(values):
    total_difference = sum(abs(a - b) for a in values for b in values)
    return total_difference / (2 * len(values) * sum(values))


def projected(masses, sine_factors):
    assert len(masses) == len(sine_factors)
    return [m * s for m, s in zip(masses, sine_factors)]


one = Fraction(1)
half = Fraction(1, 2)
equal = [Fraction(10), Fraction(10)]
unequal = [Fraction(10), Fraction(5)]
assert projected(equal, [one, half]) == projected(unequal, [one, one])
assert gini(equal) == 0 and gini(unequal) == Fraction(1, 6)
assert gini(projected(unequal, [half, one])) == 0

masses = [Fraction(3), Fraction(7), Fraction(12)]
for factor in (one, Fraction(1, 3), Fraction(9, 10)):
    assert gini(projected(masses, [factor] * 3)) == Fraction(3, 11)


def equal_mass_projected_gini(i1, i2):
    return gini([sin(radians(i1)), sin(radians(i2))])


edge = equal_mass_projected_gini(87, 90)
inclined = equal_mass_projected_gini(20, 23)
assert 96 < inclined / edge < 98
print(round(edge, 6), round(inclined, 5), round(inclined / edge, 1))
