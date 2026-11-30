import math
from fractions import Fraction
rai_total_stated = 6449
ctrl_total_stated = 1116
rai_n_all_centers = [102, 909, 1199, 81, 32, 15, 1644, 1091, 650, 726]
ctrl_n_all_centers = [100, 419, 98, 8, 0, 0, 164, 0, 217, 110]
rai_n_reporting = [909, 81, 32, 15, 1644, 1091, 650, 726]
rai_bc_reporting = [1, 0, 0, 0, 16, 27, 11, 9]
both_rai_n = [909, 81, 1644, 650, 726]
both_rai_bc = [1, 0, 16, 11, 9]
both_ctrl_n = [419, 8, 164, 217, 110]
both_ctrl_bc = [0, 0, 2, 0, 2]

from fractions import Fraction as Fr
assert sum(rai_n_all_centers) == rai_total_stated == 6449
assert sum(ctrl_n_all_centers) == ctrl_total_stated == 1116
R = sum(rai_n_reporting); r = sum(rai_bc_reporting)
C = sum(both_ctrl_n); c = sum(both_ctrl_bc)
assert (R, r, C, c) == (5148, 64, 918, 4)
share_rai_reporting = R / rai_total_stated
share_ctrl_reporting = C / ctrl_total_stated
assert abs(share_rai_reporting - 0.798) < 0.001 and abs(share_ctrl_reporting - 0.823) < 0.001
young_rai = sum(rai_n_reporting[:4]); young_ctrl = sum(both_ctrl_n[:2])
assert (young_rai, young_ctrl) == (1037, 427)
assert abs(young_rai / R - 0.201) < 0.001 and abs(young_ctrl / C - 0.465) < 0.001
assert sum(rai_bc_reporting[:4]) + sum(both_ctrl_bc[:2]) == 1
crude_all = Fr(r, R) / Fr(c, C)
Rb = sum(both_rai_n); rb = sum(both_rai_bc)
assert (Rb, rb) == (4010, 37)
crude_both = Fr(rb, Rb) / Fr(c, C)
num_terms = [Fr(a * n0, n1 + n0) for a, n1, n0 in zip(both_rai_bc, both_rai_n, both_ctrl_n)]
den_terms = [Fr(b * n1, n1 + n0) for b, n1, n0 in zip(both_ctrl_bc, both_rai_n, both_ctrl_n)]
mh_num = sum(num_terms); mh_den = sum(den_terms)
mh = mh_num / mh_den
gliwice_share = num_terms[3] / mh_num
assert abs(float(gliwice_share) - 0.483) < 0.001
loo = [float((mh_num - nt) / (mh_den - dt)) for nt, dt in zip(num_terms, den_terms)]
assert loo.index(min(loo)) == 3 and loo.index(max(loo)) == 4
assert abs(min(loo) - 0.830) < 0.001 and abs(max(loo) - 2.485) < 0.001
muenster = Fr(both_rai_bc[2], both_rai_n[2]) / Fr(both_ctrl_bc[2], both_ctrl_n[2])
wuerzburg = Fr(both_rai_bc[4], both_rai_n[4]) / Fr(both_ctrl_bc[4], both_ctrl_n[4])
assert both_ctrl_bc[2] == 2 and both_ctrl_bc[4] == 2
assert abs(float(crude_all) - 2.853) < 0.001
assert abs(float(crude_both) - 2.118) < 0.001
assert abs(float(mh) - 1.604) < 0.002
assert abs(float(muenster) - 0.798) < 0.001 and abs(float(wuerzburg) - 0.682) < 0.001
assert wuerzburg < muenster < 1 < mh < crude_both < crude_all
pisa_share = Fr(rai_bc_reporting[5], r)
assert abs(float(pisa_share) - 0.422) < 0.001
crude_if_blank_zero = Fr(r, rai_total_stated) / Fr(c, ctrl_total_stated)
assert abs(float(crude_if_blank_zero) - 2.769) < 0.001
minsk_pct = 100 * rai_bc_reporting[0] / rai_n_reporting[0]
assert round(minsk_pct, 1) == 0.1
print(float(crude_all), float(crude_both), float(mh), min(loo), max(loo), float(muenster), float(wuerzburg), float(pisa_share))
