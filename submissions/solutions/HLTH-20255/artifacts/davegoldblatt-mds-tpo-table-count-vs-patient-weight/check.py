import math
from fractions import Fraction
pts_no_safety_concern = [29, 90, 98, 145, 12]
pts_signal_not_terminated = [44, 28, 40, 54]
pts_early_terminated = [250, 356]
romi_primary_pts = [44, 250, 28, 40, 29, 54]
meta_pts = 384

n_a = sum(pts_no_safety_concern)
n_b = sum(pts_signal_not_terminated)
n_c = sum(pts_early_terminated)
total = n_a + n_b + n_c
assert (n_a, n_b, n_c, total) == (374, 166, 606, 1146)
k_a, k_b, k_c = len(pts_no_safety_concern), len(pts_signal_not_terminated), len(pts_early_terminated)
assert (k_a, k_b, k_c) == (5, 4, 2)
assert k_a + k_b + k_c == 11
# row order: a > b > c ; enrolment order: c > a > b (leader changes, not a full reversal)
assert k_a > k_b > k_c
assert n_c > n_a > n_b and 2 * n_c > total
assert not (n_c > n_b > n_a)
shares = [round(100 * x / total, 1) for x in (n_c, n_a, n_b)]
assert shares == [52.9, 32.6, 14.5]
# the lead needs both early-terminated rows
assert all(n_c - x < n_a for x in pts_early_terminated)
largest = max(pts_early_terminated)
rest = total - largest
assert largest == 356 and rest == 790
loo = [round(100 * x / rest, 1) for x in (n_c - largest, n_a)]
assert loo == [31.6, 47.3]
# meta-analysis row is not a sum of the listed romiplostim rows or of any subset of them
romi_sum = sum(romi_primary_pts)
assert romi_sum == 445 and romi_sum - meta_pts == 61
m = len(romi_primary_pts)
subset_sums = {sum(romi_primary_pts[i] for i in range(m) if (mask >> i) & 1) for mask in range(1 << m)}
assert meta_pts not in subset_sums
print(n_a, n_b, n_c, total, shares, loo, romi_sum, meta_pts in subset_sums)
