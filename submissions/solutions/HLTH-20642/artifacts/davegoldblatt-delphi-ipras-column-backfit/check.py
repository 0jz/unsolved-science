import math
from fractions import Fraction
p30 = [9, 7, 8, 1, 8, 7, 7, 9, 7, 8, 8, 8, 5, 8, 5, 6, 6, 7, 8, 7.3, 7, 7.3, 7, 9, 8, 7, 7, 7, 8]
p70 = [9, 8, 8, 4.7, 9, 8, 8.7, 9, 8, 9, 9, 9, 7, 9, 8, 8, 8, 8, 9, 9, 8, 8.7, 8, 9, 9, 8, 8.7, 9, 9]
printed_ipras_minus_ipr = [15.0, 8.38, 11.25, 4.36, 12.13, 8.38, 8.99, 15.0, 8.38, 12.13, 12.13, 12.13, 1.75, 12.13, 2.63, 5.5, 5.5, 8.38, 12.13, 10.11, 8.38, 9.85, 8.38, 15.0, 12.13, 8.38, 8.99, 9.25, 12.13]
scale_min = 1
scale_max = 9

assert len(p30) == len(p70) == len(printed_ipras_minus_ipr) == 29
mid = (scale_min + scale_max) / 2
q = printed_ipras_minus_ipr

# zero-spread rows: statements 1, 8, 24 at (9,9) and statement 3 at (8,8)
zero_spread = [i for i in range(29) if p30[i] == p70[i]]
assert zero_spread == [0, 2, 7, 23]
assert q[0] == q[7] == q[23] and p30[0] == 9 and p30[2] == 8

# slope and base under the assumed linear form, with rounding half-width 0.005
d9 = q[0]
d8 = q[2]
h = 0.005
slope = d9 - d8
slope_lo = (d9 - h) - (d8 + h)
slope_hi = (d9 + h) - (d8 - h)
base = 4 * d8 - 3 * d9
base_lo = 4 * (d8 - h) - 3 * (d9 + h)
base_hi = 4 * (d8 + h) - 3 * (d9 - h)
assert abs(slope - 3.75) < 1e-9 and abs(base) < 1e-9
assert 3.73 < slope_lo and slope_hi < 3.77
assert -0.04 < base_lo and base_hi < 0.04

# unit coefficient on spread: rows sharing centre 8 (statements 3, 22, 28)
for i in (21, 27):
    assert abs((p30[i] + p70[i]) / 2 - 8) < 1e-9
    assert abs((q[2] - q[i]) - (p70[i] - p30[i])) < 0.011

fit = [slope * abs((a + b) / 2 - mid) - (b - a) for a, b in zip(p30, p70)]
max_err = max(abs(f - x) for f, x in zip(fit, q))
assert max_err <= 0.0051
assert all(f > 0 for f in fit)

# labelled assumption, not from the packet: commonly cited constants 2.35 and 1.5
ALT_BASE = 2.35
ALT_SLOPE = 1.5
alt = [ALT_BASE + ALT_SLOPE * abs((a + b) / 2 - mid) - (b - a) for a, b in zip(p30, p70)]
assert base_hi < ALT_BASE and slope_lo > ALT_SLOPE
assert all(x > 0 for x in alt)
alt_gap = [abs(x - y) for x, y in zip(alt, q)]
assert min(alt_gap) > 0.09 and alt_gap.index(min(alt_gap)) == 12
assert 6.6 < max(alt_gap) < 6.7

i13 = 12
i15 = 14
assert fit.index(min(fit)) == i13 and abs(fit[i13] - 1.75) < 1e-9
assert alt.index(min(alt)) == i15 and abs(alt[i15] - 1.60) < 1e-9
assert fit[i13] < fit[i15] and alt[i13] > alt[i15]
assert abs(alt[i13] - 1.85) < 1e-9
print(round(max_err, 4), round(fit[i13], 3), round(fit[i15], 3), round(alt[i13], 3), round(alt[i15], 3), round(min(alt_gap), 3), round(max(alt_gap), 3))
