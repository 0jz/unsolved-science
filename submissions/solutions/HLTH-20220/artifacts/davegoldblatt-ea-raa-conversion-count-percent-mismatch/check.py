import math
from fractions import Fraction
n_total = 54
n_preop_detected = 7
n_right_preop = 3
n_left_preop = 4
n_found_at_rt = 47
pct_found_at_rt = 87
n_same_approach = 29
pct_same_approach = 61.7
n_converted = 15
pct_converted = 38.3

from fractions import Fraction as F
def shows(k, d, pct, places=1):
    half = F(1, 2 * 10**places)
    return F(str(pct)) - half <= F(100 * k, d) < F(str(pct)) + half
assert n_preop_detected + n_found_at_rt == n_total
assert n_right_preop + n_left_preop == n_preop_detected
assert shows(n_found_at_rt, n_total, pct_found_at_rt, 0)
accounted = n_same_approach + n_converted
unaccounted = n_found_at_rt - accounted
assert accounted == 44 and unaccounted == 3
assert shows(n_same_approach, n_found_at_rt, pct_same_approach)
assert not shows(n_converted, n_found_at_rt, pct_converted)
pct_converted_from_count = round(float(F(100 * n_converted, n_found_at_rt)), 1)
assert pct_converted_from_count == 31.9
dens_for_same = [d for d in range(n_same_approach, n_total + 1) if shows(n_same_approach, d, pct_same_approach)]
dens_for_conv = [d for d in range(n_converted, n_total + 1) if shows(n_converted, d, pct_converted)]
nums_for_conv_pct = [k for k in range(n_found_at_rt + 1) if shows(k, n_found_at_rt, pct_converted)]
assert dens_for_same == [47]
assert dens_for_conv == []
assert nums_for_conv_pct == [18]
assert nums_for_conv_pct[0] + n_same_approach == n_found_at_rt
assert nums_for_conv_pct[0] - n_converted == unaccounted
pct_same_if_44 = round(float(F(100 * n_same_approach, accounted)), 1)
pct_conv_if_44 = round(float(F(100 * n_converted, accounted)), 1)
assert (pct_same_if_44, pct_conv_if_44) == (65.9, 34.1)
print('accounted', accounted, 'of', n_found_at_rt, 'unaccounted', unaccounted)
print('15/47 displays as', pct_converted_from_count, '; 38.3% of 47 needs numerator', nums_for_conv_pct[0])
