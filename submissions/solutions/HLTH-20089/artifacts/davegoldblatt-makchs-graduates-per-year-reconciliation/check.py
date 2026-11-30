import math
from fractions import Fraction
total_graduates_2006_2010 = 2027
graduates_2010 = 692
prior_average_printed = 334
abstract_per_year_floor = 600

from fractions import Fraction

prior_total = total_graduates_2006_2010 - graduates_2010
assert prior_total == 1335
per_class = {m: Fraction(prior_total, m) for m in (3, 4, 5)}
consistent = [m for m in per_class if round(float(per_class[m])) == prior_average_printed]
assert consistent == [4]
prior_mean = per_class[4]
assert prior_mean == Fraction(1335, 4)
assert float(prior_mean) == 333.75

mean5 = Fraction(total_graduates_2006_2010, 5)
assert float(mean5) == 405.4
assert mean5 < abstract_per_year_floor
share_of_floor = float(mean5) / abstract_per_year_floor
assert abs(share_of_floor - 0.6757) < 0.0005

ratio_2010_to_prior = graduates_2010 / float(prior_mean)
assert abs(ratio_2010_to_prior - 2.0734) < 0.0005
share_2010 = graduates_2010 / total_graduates_2006_2010
assert abs(share_2010 - 0.3414) < 0.0005

min_over = abstract_per_year_floor + 1
max_prior_classes_over = prior_total // min_over
assert max_prior_classes_over == 2
assert 3 * min_over > prior_total
max_classes_over_total = max_prior_classes_over + (1 if graduates_2010 > abstract_per_year_floor else 0)
assert max_classes_over_total == 3
print(prior_total, float(prior_mean), float(mean5), round(ratio_2010_to_prior, 3), max_prior_classes_over)
