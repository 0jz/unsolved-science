"""Element balances in the two hypothetical material-accounting examples."""
from fractions import Fraction

consumed = 100
for magnesium_fluoride, sulfate, sulfur_fraction in ((300, 100, 1), (300, 0, 0)):
    assert magnesium_fluoride > sulfate
    assert Fraction(2 * magnesium_fluoride, 6 * consumed) == 1
    assert Fraction(sulfate, consumed) == sulfur_fraction
mass_bound = Fraction(120, 62) * Fraction(2, 6)
assert mass_bound == Fraction(20, 31)
assert 1 - mass_bound == Fraction(11, 31)
print("Mass-order fluorine recovery bound", mass_bound)
