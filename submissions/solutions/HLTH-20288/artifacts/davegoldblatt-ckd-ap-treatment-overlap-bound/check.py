import math
from fractions import Fraction
n_respondents = 135
pct_antihistamine = 96
pct_moisturizer = 93
pct_dialysis = 70

n = n_respondents
tot = pct_antihistamine + pct_moisturizer + pct_dialysis
assert tot == 259 and tot > 100
def counts(p):
    return [k for k in range(n + 1) if (200*k + n)//(2*n) == p]
ah = counts(pct_antihistamine)
mo = counts(pct_moisturizer)
di = counts(pct_dialysis)
assert ah == [129, 130] and mo == [125, 126] and di == [94, 95]
pair_min = min(ah) + min(mo) - n
triple_min = min(ah) + min(mo) + min(di) - 2*n
triple_max = min(max(ah), max(mo), max(di))
assert pair_min == 119 and triple_min == 78 and triple_max == 95
point_triple = tot - 200
assert point_triple == 59
twice_floor_pct = 2*tot - 3 - 400
assert twice_floor_pct == 115 and twice_floor_pct > 100
assert 200*triple_min >= twice_floor_pct*n
assert round(100*triple_min/n, 1) == 57.8
assert round(100*pair_min/n, 1) == 88.1
assert round(100*triple_max/n, 1) == 70.4
assert 2*triple_min > n
non_ah_max = n - min(ah)
assert non_ah_max == 6
print('all-three count bounds if denominator is 135:', triple_min, triple_max, 'of', n)
print('antihistamine and moisturizer minimum:', pair_min)
print('maximum respondents not endorsing antihistamines:', non_ah_max)
print('all-three minimum share for any shared denominator (%):', twice_floor_pct/2)
