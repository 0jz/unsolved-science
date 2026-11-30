import math
from fractions import Fraction
asian_men_mh_main = [-7.1, -12.4, -1.78]
asian_men_mh_sub = [-5.08, -9.32, -0.83]
hisp_men_unmet_mh_sub = [-2.06, -3.67, -0.45]
black_women_unmet_sud_main = [1.02, 0.14, 1.91]
black_women_unmet_sud_sub = [-1.32, -2.52, -0.13]
black_men_unmet_sud_main = [-1.65, -3.3, -0.001]
hisp_women_aud_mh_main = [7.44, 0.67, 14.2]
alpha_conservative = 0.01
t975_df30 = 2.0423
t995_df30 = 2.75
t975_df60 = 2.0003
t995_df60 = 2.6603

import math
z95 = 1.959964
z99 = 2.575829
def zp(cell):
    est, lo, hi = cell
    assert lo < hi and abs((lo + hi) / 2 - est) <= 0.02
    se = (hi - lo) / (2 * z95)
    z = abs(est) / se
    p = math.erfc(z / math.sqrt(2))
    return se, z, p
cells = [asian_men_mh_main, asian_men_mh_sub, hisp_men_unmet_mh_sub, black_women_unmet_sud_main, black_women_unmet_sud_sub, black_men_unmet_sud_main, hisp_women_aud_mh_main]
res = [zp(c) for c in cells]
zs = [r[1] for r in res]
ps = [r[2] for r in res]
assert [round(z, 2) for z in zs] == [2.62, 2.35, 2.51, 2.26, 2.16, 1.96, 2.16]
n_pass = sum(1 for p in ps if p < alpha_conservative)
assert n_pass == 1 and ps[0] < alpha_conservative
assert 0.008 < ps[0] < 0.0095
assert 0.018 < ps[1] < 0.020
assert 0.0115 < ps[2] < 0.0128
assert all(p < 0.05 for p in ps)
# reconstructed 99% intervals for the two sub-analysis ** cells
ci99_sub_asian = (asian_men_mh_sub[0] - z99 * res[1][0], asian_men_mh_sub[0] + z99 * res[1][0])
ci99_sub_hisp = (hisp_men_unmet_mh_sub[0] - z99 * res[2][0], hisp_men_unmet_mh_sub[0] + z99 * res[2][0])
assert ci99_sub_asian[0] < 0 < ci99_sub_asian[1]
assert ci99_sub_hisp[0] < 0 < ci99_sub_hisp[1]
# rounding robustness: half a unit in the last printed decimal (0.005)
def z_extreme(cell, favourable):
    est, lo, hi = cell
    d = 0.005
    if favourable:
        return (abs(est) + d) / ((hi - lo - 2 * d) / (2 * z95))
    return (abs(est) - d) / ((hi - lo + 2 * d) / (2 * z95))
assert z_extreme(asian_men_mh_sub, True) < z99
assert z_extreme(hisp_men_unmet_mh_sub, True) < z99
assert z_extreme(asian_men_mh_main, False) > z99
# t-reference sensitivity: a cell clears .01 only if |est|/half-width exceeds t(.995)/t(.975)
def ratio_range(cell):
    est, lo, hi = cell
    d = 0.005
    low = (abs(est) - d) / ((hi - lo + 2 * d) / 2)
    mid = abs(est) / ((hi - lo) / 2)
    high = (abs(est) + d) / ((hi - lo - 2 * d) / 2)
    return low, mid, high
crit_norm = z99 / z95
crit60 = t995_df60 / t975_df60
crit30 = t995_df30 / t975_df30
assert 1.314 < crit_norm < 1.315 and 1.329 < crit60 < 1.331 and 1.346 < crit30 < 1.347
r_lo, r_mid, r_hi = ratio_range(asian_men_mh_main)
assert 1.3345 < r_lo < 1.3355 and 1.3365 < r_mid < 1.3375 and 1.3385 < r_hi < 1.3395
assert crit60 < r_lo and r_hi < crit30
ra = ratio_range(asian_men_mh_sub)
rh = ratio_range(hisp_men_unmet_mh_sub)
assert 1.196 < ra[1] < 1.198 and 1.279 < rh[1] < 1.281
assert ra[2] < crit_norm and rh[2] < crit_norm
print([round(z, 3) for z in zs], [round(p, 4) for p in ps], ci99_sub_asian, ci99_sub_hisp)
print('critical ratios normal/df60/df30', round(crit_norm, 3), round(crit60, 3), round(crit30, 3), '; main Asian men ratio', round(r_mid, 3), '; sub-analysis ratios', round(ra[1], 3), round(rh[1], 3))
