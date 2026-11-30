from fractions import Fraction as F

review_gem, review_fu = 49, 28
trial_gem, trial_fu = F("49.1"), F("48.1")
review_gap = review_gem - review_fu
trial_gap = trial_gem - trial_fu
rounding_budget = 2*F("0.5") + 2*F("0.05")
assert review_gap == 21 and trial_gap == 1
assert trial_fu - review_fu == F("20.1")
assert review_gap - trial_gap - rounding_budget == F("18.9")
print(review_gap, float(trial_gap), float(review_gap-trial_gap-rounding_budget))
