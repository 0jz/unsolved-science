"""Compare completeness using all questions and applicable questions."""
from fractions import Fraction

answered = [(1, 0, 0), (1, 1, 1), (1, 1, 0)]
applicable = [(1, 0, 0), (1, 1, 1), (1, 1, 1)]
flat = [Fraction(sum(row), 3) for row in answered]
conditional = [Fraction(sum(a for a, use in zip(row, mask) if use), sum(mask))
               for row, mask in zip(answered, applicable)]
threshold = Fraction(2, 3)
assert [s >= threshold for s in flat] == [False, True, True]
assert [s >= threshold for s in conditional] == [True, True, True]
assert conditional[-1] == threshold
print(flat, conditional)
