import math
from fractions import Fraction
n_total = 1128
morb_early_pct = 41.4
morb_late_pct = 5.6
mort_early_pct = 21.9
mort_late_pct = 0.5
n_transplants = 2
tx_year_1 = 2006
tx_year_2 = 2010
alive_years_1 = 12
alive_years_2 = 8

from fractions import Fraction as F
from math import ceil
def counts(pct, n):
    p = F(str(pct))
    lo = (p - F(1, 20)) / 100 * n
    hi = (p + F(1, 20)) / 100 * n
    return list(range(ceil(lo), ceil(hi)))
early = [n for n in range(1, n_total + 1) if counts(morb_early_pct, n) and counts(mort_early_pct, n)]
n_early_min = early[0]
assert n_early_min == 128
assert counts(morb_early_pct, 128) == [53] and counts(mort_early_pct, 128) == [28]
late = {n: counts(mort_late_pct, n) for n in range(1, n_total - n_early_min + 1) if counts(mort_late_pct, n) and counts(morb_late_pct, n)}
n_late_min = min(late)
assert n_late_min == 195 and late[195] == [1] and counts(morb_late_pct, 195) == [11]
assert max(late) == 1000
late_deaths = sorted({d for ds in late.values() for d in ds})
assert late_deaths == [1, 2, 3, 4, 5]
for n_w, d_w in [(195, 1), (378, 2), (570, 3), (750, 4), (910, 5)]:
    assert late[n_w] == [d_w]
def ratio_bounds(a, b):
    a, b, h = F(str(a)), F(str(b)), F(1, 20)
    return float(a / b), float((a - h) / (b + h)), float((a + h) / (b - h))
mort_fold, mort_lo, mort_hi = ratio_bounds(mort_early_pct, mort_late_pct)
morb_fold, morb_lo, morb_hi = ratio_bounds(morb_early_pct, morb_late_pct)
assert abs(mort_fold - 43.8) < 1e-9 and 39.7 < mort_lo < 39.8 and 48.7 < mort_hi < 48.8
assert 7.39 < morb_fold < 7.40 and 7.31 < morb_lo < 7.33 and 7.46 < morb_hi < 7.48
tx_share_pct = float(F(100 * n_transplants, n_total))
assert round(tx_share_pct, 2) == 0.18
assert tx_year_1 + alive_years_1 == tx_year_2 + alive_years_2 == 2018
print('minimum early-period patients', n_early_min, 'late-period patients', n_late_min, 'to', max(late))
print('late-period deaths compatible with 0.5%', late_deaths)
print('mortality ratio', mort_fold, 'rounding range', round(mort_lo, 1), round(mort_hi, 1))
print('transplants as % of series', round(tx_share_pct, 2))
