"""Count days of persistent suppression in the two synthetic predictions."""
from fractions import Fraction

q = Fraction(1, 4)
predictions = [[q, 1, 1, 1], [q, q, q, q]]
passes = [sum(value <= Fraction(1, 2) for value in model) for model in predictions]
assert passes == [1, 4]
assert [count == len(model) for count, model in zip(passes, predictions)] == [False, True]
print(passes)
