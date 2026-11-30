import math
from fractions import Fraction
albain_n = 202
albain_pcr_pct = 17.7
montemuino_crt_n = 47
montemuino_crt_pct = 46.8
montemuino_ict_n = 52
montemuino_ict_pct = 7.7
whole_pct_n = [264, 260, 167, 81, 117, 115, 90]
whole_pct = [46, 29, 5, 33, 16, 12, 19]

from fractions import Fraction
def shows_as(k, d, lo, hi):
    return lo * d <= 10000 * k < hi * d
def window_tenths(pct):
    t = round(pct * 10)
    return (t * 10 - 5, t * 10 + 10)
def window_whole(pct):
    return (pct * 100 - 50, pct * 100 + 100)
def counts(d, win):
    return [k for k in range(d + 1) if shows_as(k, d, win[0], win[1])]
w_alb = window_tenths(albain_pcr_pct)
w_two_dec = (1769.5, 1770.5)
assert w_alb == (1765, 1780)
assert counts(albain_n, w_alb) == []
assert Fraction(35, albain_n) < Fraction(1765, 10000)
assert Fraction(36, albain_n) >= Fraction(1780, 10000)
compatible = [d for d in range(1, albain_n + 1) if counts(d, w_alb)]
largest = max(compatible)
smallest = min(compatible)
min_excluded = albain_n - largest
assert largest == 198 and counts(198, w_alb) == [35] and min_excluded == 4
assert smallest == 45 and counts(45, w_alb) == [8]
assert len(compatible) > 20 and counts(113, w_alb) == [20]
assert counts(203, w_alb) == [36]
assert counts(albain_n, w_two_dec) == [] and counts(198, w_two_dec) == []
assert counts(montemuino_crt_n, window_tenths(montemuino_crt_pct)) == [22]
assert counts(montemuino_ict_n, window_tenths(montemuino_ict_pct)) == [4]
assert all(counts(n, window_whole(p)) for n, p in zip(whole_pct_n, whole_pct))
print('35/202 =', round(100 * 35 / 202, 2), '36/202 =', round(100 * 36 / 202, 2))
print('compatible denominators up to 202:', len(compatible), 'smallest', smallest, 'largest', largest)
print('ceiling under subset assumption:', largest, 'minimum excluded:', min_excluded)
print('Montemuino counts:', 22, 'of', montemuino_crt_n, 'and', 4, 'of', montemuino_ict_n)
