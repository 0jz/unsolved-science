import math
from fractions import Fraction
cesar_rr = 0.69
cesar_ci_low = 0.05
cesar_ci_high = 0.97
cesar_p = 0.03
eolia_rr = 0.76
eolia_ci_low = 0.55
eolia_ci_high = 1.04
eolia_p = 0.09

import math
Z = 1.959964
def p_two_sided(z):
    return math.erfc(abs(z) / math.sqrt(2))
# control row: EOLIA
gm_eolia = math.sqrt(eolia_ci_low * eolia_ci_high)
se_eolia = math.log(eolia_ci_high / eolia_ci_low) / (2 * Z)
p_eolia = p_two_sided(math.log(eolia_rr) / se_eolia)
assert round(gm_eolia, 2) == eolia_rr
assert round(p_eolia, 2) == eolia_p
eolia_band = ((eolia_rr - 0.005) ** 2 / (eolia_ci_high + 0.005), (eolia_rr + 0.005) ** 2 / (eolia_ci_high - 0.005))
assert eolia_band[0] <= eolia_ci_low <= eolia_band[1]
# CESAR
gm_cesar = math.sqrt(cesar_ci_low * cesar_ci_high)
assert abs(gm_cesar - 0.2202) < 0.0005
assert abs(gm_cesar - cesar_rr) > 0.4
se_upper = (math.log(cesar_ci_high) - math.log(cesar_rr)) / Z
p_from_upper = p_two_sided(math.log(cesar_rr) / se_upper)
assert round(p_from_upper, 2) == cesar_p
assert 0.032 < p_from_upper < 0.034
se_lower = (math.log(cesar_rr) - math.log(cesar_ci_low)) / Z
p_from_lower = p_two_sided(math.log(cesar_rr) / se_lower)
assert 0.77 < p_from_lower < 0.79
implied_low = cesar_rr ** 2 / cesar_ci_high
assert round(implied_low, 2) == 0.49
cesar_band = ((cesar_rr - 0.005) ** 2 / (cesar_ci_high + 0.005), (cesar_rr + 0.005) ** 2 / (cesar_ci_high - 0.005))
assert 0.48 < cesar_band[0] < cesar_band[1] < 0.51
assert not (cesar_band[0] <= cesar_ci_low <= cesar_band[1])
fold = implied_low / cesar_ci_low
assert 9 < fold < 10.5
print('EOLIA control: midpoint', round(gm_eolia, 3), 'p', round(p_eolia, 3))
print('CESAR: p from upper', round(p_from_upper, 3), 'p from lower', round(p_from_lower, 2), 'implied lower', round(implied_low, 3), 'band', [round(x, 3) for x in cesar_band], 'fold', round(fold, 1))

# Reconstruct the adverse endpoint from the published survivor counts.
rr = ((90 - 57) / 90) / ((87 - 41) / 87)
se_log_rr = math.sqrt(1/33 - 1/90 + 1/46 - 1/87)
interval = (rr*math.exp(-1.96*se_log_rr), rr*math.exp(1.96*se_log_rr))
assert 0.48 < interval[0] < 0.51 and 0.96 < interval[1] < 0.99
print(rr, interval)
