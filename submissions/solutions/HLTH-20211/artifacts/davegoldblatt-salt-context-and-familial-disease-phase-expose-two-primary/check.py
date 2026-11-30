"""Evaluate the constructed labels and predictors in both benchmark examples."""
from fractions import Fraction

def accuracy(labels, outputs):
    return Fraction(sum(y == prediction for y, prediction in zip(labels, outputs)), len(labels))

truth = (0, 1)
assert max(accuracy(truth, (bit, bit)) for bit in (0, 1)) == Fraction(1, 2)
has_inclusion_sign = (False, True)
assert Fraction(sum(has_inclusion_sign), 2) == Fraction(1, 2)
predictions = [(0, 1), (1, 1)]
recoded, independent = (0, 1), (1, 1)
assert [accuracy(recoded, p) for p in predictions] == [1, Fraction(1, 2)]
assert [accuracy(independent, p) for p in predictions] == [Fraction(1, 2), 1]
print("Coverage", Fraction(sum(has_inclusion_sign), 2))
