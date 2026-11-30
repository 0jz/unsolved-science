import math
from fractions import Fraction
swog_hr = 0.72
swog_lo = 0.55
swog_hi = 0.96
swog_ci_level = 95
swog_p = 0.023
eortc_hr = 1.09
eortc_lo = 0.67
eortc_hi = 1.79
eortc_ci_level = 98
eortc_p = 0.68

import math
def phi(x):
    return 0.5 * (1 + math.erf(x / math.sqrt(2)))
def quantile(p):
    lo, hi = 0.0, 10.0
    for _ in range(200):
        mid = (lo + hi) / 2
        if phi(mid) < p:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2
def two_sided_p(z):
    return math.erfc(abs(z) / math.sqrt(2))
def se(lo, hi, zc):
    return (math.log(hi) - math.log(lo)) / (2 * zc)
z95 = quantile(1 - (1 - swog_ci_level / 100) / 2)
z98 = quantile(1 - (1 - eortc_ci_level / 100) / 2)
assert abs(z95 - 1.95996) < 1e-4 and abs(z98 - 2.32635) < 1e-4
se_swog = se(swog_lo, swog_hi, z95)
se_eortc = se(eortc_lo, eortc_hi, z98)
p_swog = two_sided_p(math.log(swog_hr) / se_swog)
p_eortc = two_sided_p(math.log(eortc_hr) / se_eortc)
p_eortc_if95 = two_sided_p(math.log(eortc_hr) / se(eortc_lo, eortc_hi, z95))
assert abs(p_eortc - eortc_p) < 0.006 and p_eortc_if95 > 0.72
assert 0.015 < p_swog < 0.027 and abs(p_swog - swog_p) < 0.006
eortc95_lo = math.exp(math.log(eortc_hr) - z95 * se_eortc)
eortc95_hi = math.exp(math.log(eortc_hr) + z95 * se_eortc)
assert 0.715 < eortc95_lo < 0.726 and 1.64 < eortc95_hi < 1.66
d = math.log(eortc_hr) - math.log(swog_hr)
se_d = math.sqrt(se_swog ** 2 + se_eortc ** 2)
z_het = d / se_d
p_het = two_sided_p(z_het)
ratio = math.exp(d)
ratio_lo = math.exp(d - z95 * se_d)
ratio_hi = math.exp(d + z95 * se_d)
assert 1.60 < z_het < 1.66 and 0.095 < p_het < 0.11
assert 1.50 < ratio < 1.53 and 0.90 < ratio_lo < 0.94 and 2.45 < ratio_hi < 2.54
q = z_het ** 2
i2 = (q - 1) / q
assert 2.6 < q < 2.7 and 0.60 < i2 < 0.64
h = 0.005
z_max = (math.log(eortc_hr + h) - math.log(swog_hr - h)) / math.sqrt(se(swog_lo + h, swog_hi - h, z95) ** 2 + se(eortc_lo + h, eortc_hi - h, z98) ** 2)
z_min = (math.log(eortc_hr - h) - math.log(swog_hr + h)) / math.sqrt(se(swog_lo - h, swog_hi + h, z95) ** 2 + se(eortc_lo - h, eortc_hi + h, z98) ** 2)
assert 1.5 < z_min < z_het < z_max < 1.75 < z95
p_at_zmax = two_sided_p(z_max)
p_at_zmin = two_sided_p(z_min)
assert 0.085 < p_at_zmax < 0.10 < p_at_zmin < 0.125
print('SE log HR: SWOG', round(se_swog, 3), 'EORTC', round(se_eortc, 3))
print('EORTC p recomputed', round(p_eortc, 3), 'if interval were 95%', round(p_eortc_if95, 3))
print('EORTC 95% CI', round(eortc95_lo, 2), round(eortc95_hi, 2))
print('ratio of HRs', round(ratio, 2), 'CI', round(ratio_lo, 2), round(ratio_hi, 2))
print('z', round(z_het, 2), 'p', round(p_het, 3), 'Q', round(q, 2), 'I2', round(i2, 2))
print('rounding envelope z', round(z_min, 2), round(z_max, 2), 'p', round(p_at_zmax, 3), round(p_at_zmin, 3))
