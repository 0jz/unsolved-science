import math
from fractions import Fraction
n_total = 239
n_stricture = 36
extrav_strict_num = 16
extrav_non_num = 34
extrav_non_den = 183
bact_non_num = 71
bact_non_den = 203

from fractions import Fraction as F
import math
non_stricture = n_total - n_stricture
assert non_stricture == 203 == bact_non_den
gap = non_stricture - extrav_non_den
assert gap == 20
pct = lambda x, y: int(F(100*x, y) + F(1, 2))
assert pct(n_stricture, n_total) == 15
assert pct(extrav_strict_num, n_stricture) == 44
assert pct(extrav_non_num, extrav_non_den) == 19
assert pct(extrav_non_num, non_stricture) == 17
assert pct(bact_non_num, bact_non_den) == 35
a = extrav_strict_num
b = n_stricture - a
c = extrav_non_num
d = extrav_non_den - c
assert (a, b, c, d) == (16, 20, 34, 149)
or_cc = F(a*d, b*c)
or_low = F(a*d, b*(c + gap))
or_high = F(a*(d + gap), b*c)
assert round(float(or_cc), 2) == 3.51
assert round(float(or_low), 2) == 2.21
assert round(float(or_high), 2) == 3.98
assert or_low > 2
se = math.sqrt(1/a + 1/b + 1/c + 1/d)
ci_low = math.exp(math.log(float(or_cc)) - 1.96*se)
ci_high = math.exp(math.log(float(or_cc)) + 1.96*se)
assert round(ci_low, 2) == 1.65
assert round(ci_high, 2) == 7.46
assert ci_low < float(or_low) and float(or_high) < ci_high
prev_low = F(c, non_stricture)
prev_high = F(c + gap, non_stricture)
assert round(100*float(prev_low), 1) == 16.7
assert round(100*float(prev_high), 1) == 26.6
print('unaccounted patients without recorded stricture:', gap)
print('crude OR complete-case, low, high:', float(or_cc), float(or_low), float(or_high))
print('Woolf 95% CI for complete-case OR:', ci_low, ci_high)
print('extravasation prevalence range among 203:', float(prev_low), float(prev_high))
