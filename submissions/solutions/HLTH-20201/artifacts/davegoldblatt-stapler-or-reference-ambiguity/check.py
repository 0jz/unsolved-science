import math
from fractions import Fraction
n_total = 283
pct_hand_sewn = 44.5
pct_pj = 24
pct_stapler = 31.5
pct_surg_morbidity = 50.2
pct_stapler_morbidity = 65.2
or_reported = 3.61

from fractions import Fraction as F
import math
half_up = lambda x: math.floor(x + F(1, 2))
tenths = lambda k, m: half_up(F(1000*k, m))
N = n_total
morb = [k for k in range(N + 1) if tenths(k, N) == round(pct_surg_morbidity*10)]
hand = [k for k in range(N + 1) if tenths(k, N) == round(pct_hand_sewn*10)]
pj = [k for k in range(N + 1) if half_up(F(100*k, N)) == pct_pj]
assert morb == [142] and hand == [126] and pj == [67, 68, 69]
n_h = hand[0]
stap = [(N - n_h - j, e) for j in pj for e in range(N - n_h - j + 1) if tenths(e, N - n_h - j) == round(pct_stapler_morbidity*10)]
assert stap == [(89, 58)]
n_s, e_s = stap[0]
assert tenths(n_s, N) == 314
assert abs(100*n_s/N - pct_stapler) < 0.06
n_o = N - n_s
e_o = morb[0] - e_s
assert (n_o, e_o) == (194, 84)
assert round(100*e_o/n_o, 1) == 43.3
or_pooled = F(e_s*(n_o - e_o), (n_s - e_s)*e_o)
assert or_pooled == F(6380, 2604)
assert round(float(or_pooled), 2) == 2.45
target = round(or_reported*100)
assert target == 361 and half_up(100*or_pooled) != target
n_p = n_o - n_h
assert n_p == 68
hs = [m for m in range(max(1, e_o - n_p), min(n_h, e_o) + 1) if half_up(100*F(e_s*(n_h - m), (n_s - e_s)*m)) == target]
ps = [j for j in range(max(1, e_o - n_h), min(n_p, e_o) + 1) if half_up(100*F(e_s*(n_p - j), (n_s - e_s)*j)) == target]
assert hs == [43] and ps == []
e_p = e_o - hs[0]
assert e_p == 41
assert round(100*hs[0]/n_h, 1) == 34.1
assert round(100*e_p/n_p, 1) == 60.3
print('stapler events/n:', e_s, n_s, 'other closures events/n:', e_o, n_o)
print('crude pooled OR:', float(or_pooled), 'reported:', or_reported)
print('witness hand-sewn events:', hs[0], 'of', n_h, '-> anastomosis', e_p, 'of', n_p)
