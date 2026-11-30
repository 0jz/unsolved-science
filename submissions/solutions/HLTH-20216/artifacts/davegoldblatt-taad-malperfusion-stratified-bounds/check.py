import math
from fractions import Fraction
n_cases = 59
n_preop_malperf = 17
pct_preop_printed = 28.8
n_femoral = 7
n_axillary = 52
n_event = 5
pct_event_printed = 8.5
n_persistent = 3

from fractions import Fraction

assert n_femoral + n_axillary == n_cases
assert round(100 * n_preop_malperf / n_cases, 1) == pct_preop_printed
assert round(100 * n_event / n_cases, 1) == pct_event_printed

n_new = n_event - n_persistent
n_no_preop = n_cases - n_preop_malperf
assert n_new == 2 and n_no_preop == 42

# A1: the 3 'remained' cases are among those with preoperative malperfusion
lo_preop = Fraction(n_persistent, n_preop_malperf)
hi_preop = Fraction(n_event, n_preop_malperf)
lo_no_preop = Fraction(0, n_no_preop)
hi_no_preop = Fraction(n_new, n_no_preop)
assert round(float(lo_preop) * 100, 1) == 17.6
assert round(float(hi_preop) * 100, 1) == 29.4
assert lo_no_preop == 0 and round(float(hi_no_preop) * 100, 1) == 4.8

# new events against denominators that do not depend on preoperative status
new_all = Fraction(n_new, n_cases)
new_axillary = Fraction(n_new, n_axillary)
assert round(float(new_all) * 100, 1) == 3.4
assert round(float(new_axillary) * 100, 1) == 3.8
print(n_new, n_no_preop, float(lo_preop), float(hi_preop), float(hi_no_preop), float(new_all), float(new_axillary))
