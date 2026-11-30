import math
from fractions import Fraction
diet_oral_all = 9998
diet_oral_2000 = 8488
triple_all = [959, 1216, 2421, 357, 207, 71, 1497]
triple_2000 = [862, 1059, 2145, 306, 196, 68, 1394]
triple_pct_printed = [90, 87, 89, 86, 95, 96, 93]
diet_x_all = [74590, 58032, 74834, 28488, 5182, 3561, 90685]
oral_x_all = [15625, 30839, 16120, 4525, 3114, 852, 6106]

# row order follows Table 3: cardiovascular, cancer, diabetes, hypertension, pregnancy, alzheimer, obesity
assert len(triple_all) == len(triple_2000) == len(diet_x_all) == len(oral_x_all) == 7
# nesting checks: a three-term count cannot exceed any two-term parent
assert all(t <= d and t <= o and t <= diet_oral_all for t, d, o in zip(triple_all, diet_x_all, oral_x_all))
assert all(b <= a for a, b in zip(triple_all, triple_2000))
assert all(b <= diet_oral_2000 for b in triple_2000)
# printed percentages reproduce
assert [int(100 * b / a + 0.5) for a, b in zip(triple_all, triple_2000)] == triple_pct_printed
assert int(100 * diet_oral_2000 / diet_oral_all + 0.5) == 85

def none_bounds(total, parts):
    # union of subsets lies between max(parts) and min(total, sum(parts))
    lo_none = total - min(total, sum(parts))
    hi_none = total - max(parts)
    return lo_none, hi_none

triple_pre = [a - b for a, b in zip(triple_all, triple_2000)]
diet_oral_pre = diet_oral_all - diet_oral_2000
assert triple_pre == [97, 157, 276, 51, 11, 3, 103]
assert diet_oral_pre == 1510
assert all(p <= diet_oral_pre for p in triple_pre)

all_lo, all_hi = none_bounds(diet_oral_all, triple_all)
rec_lo, rec_hi = none_bounds(diet_oral_2000, triple_2000)
pre_lo, pre_hi = none_bounds(diet_oral_pre, triple_pre)
assert sum(triple_all) == 6728 and sum(triple_2000) == 6030 and sum(triple_pre) == 698
assert (all_lo, all_hi) == (3270, 7577)
assert (rec_lo, rec_hi) == (2458, 6343)
assert (pre_lo, pre_hi) == (812, 1234)
# the all-years floor is below one third
assert 3 * all_lo < diet_oral_all
share_all_lo = 100 * all_lo / diet_oral_all
share_all_hi = 100 * all_hi / diet_oral_all
share_rec_lo = 100 * rec_lo / diet_oral_2000
share_rec_hi = 100 * rec_hi / diet_oral_2000
share_pre_lo = 100 * pre_lo / diet_oral_pre
share_pre_hi = 100 * pre_hi / diet_oral_pre
assert abs(share_all_lo - 32.71) < 0.01
assert abs(share_all_hi - 75.79) < 0.01
assert abs(share_rec_lo - 28.96) < 0.01
assert abs(share_rec_hi - 74.73) < 0.01
assert abs(share_pre_lo - 53.77) < 0.01
assert abs(share_pre_hi - 81.72) < 0.01
# period intervals overlap, so no ordering of the true uncovered shares follows
assert share_pre_lo < share_rec_hi and share_rec_lo < share_pre_hi
print(all_lo, all_hi, round(share_all_lo, 1), round(share_all_hi, 1), round(share_rec_lo, 1), round(share_rec_hi, 1), round(share_pre_lo, 1), round(share_pre_hi, 1))
