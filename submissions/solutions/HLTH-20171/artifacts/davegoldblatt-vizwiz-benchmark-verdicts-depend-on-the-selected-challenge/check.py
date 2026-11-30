"""Three hypothetical track verdicts and two independent-null families."""
from fractions import Fraction

advantage = (1, -1, -1)
assert [gap > 0 for gap in advantage] == [True, False, False]
assert (72 + 2) // 3 == 24
alpha = Fraction(1, 20)
for size, bonferroni, percentage in [(24, 480, 71), (72, 1440, 98)]:
    assert alpha / size == Fraction(1, bonferroni)
    any_false_positive = 1 - (1 - alpha) ** size
    assert round(100 * any_false_positive) == percentage
    print(size, float(any_false_positive))
