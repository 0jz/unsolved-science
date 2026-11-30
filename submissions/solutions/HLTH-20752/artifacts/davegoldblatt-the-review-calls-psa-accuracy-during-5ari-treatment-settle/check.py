"""Distinguish strict-threshold classification and pairwise ranking."""
from fractions import Fraction

def score(controls, cases):
    ranked = sum(case > control for case in cases for control in controls)
    return ranked, sum(value > 4 for value in cases), sum(value <= 4 for value in controls)

assert score([2, 3], [5, 8]) == (4, 2, 2)
assert score([1, Fraction(3, 2)], [Fraction(5, 2), 4]) == (4, 0, 2)
assert score([3, 5], [4, 6])[0] == 3
assert score([Fraction(3, 2), Fraction(5, 2)], [3, Fraction(9, 2)])[0] == 4
assert Fraction(2 * 3, 4) == Fraction(3, 2)
print("Pairwise ordering and threshold counts reproduced")
