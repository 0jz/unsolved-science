import math
from fractions import Fraction
n_total = 123
n_hand = 39
n_prox = 46
n_endo = 38
pct_fistula = 34
pct_hand = 38
pct_prox = 26
pct_endo = 39
pct_drain = 92.8
pct_fist_morbidity = 16
pct_readmit = 4.7
pct_morbidity = 48

from fractions import Fraction
import math
def r_pct(k, n): return (200*k + n)//(2*n)
def t_pct(k, n): return (100*k)//n
def r_tenth(k, n): return (2000*k + n)//(2*n)
def t_tenth(k, n): return (1000*k)//n
arms = [(n_hand, pct_hand), (n_prox, pct_prox), (n_endo, pct_endo)]
assert sum(n for n, p in arms) == n_total
counts = []
for n, p in arms:
    r = [k for k in range(n+1) if r_pct(k, n) == p]
    t = [k for k in range(n+1) if t_pct(k, n) == p]
    assert len(r) == 1 and r == t
    counts.append(r[0])
assert counts == [15, 12, 15]
fist = sum(counts)
assert fist == 42
assert [k for k in range(n_total+1) if r_pct(k, n_total) == pct_fistula] == [fist]
assert fist in [k for k in range(n_total+1) if t_pct(k, n_total) == pct_fistula]
drain10 = round(pct_drain*10)
readm10 = round(pct_readmit*10)
drain_trunc = [k for k in range(fist+1) if t_tenth(k, fist) == drain10]
drain_round = [k for k in range(fist+1) if r_tenth(k, fist) == drain10]
readm_trunc = [k for k in range(fist+1) if t_tenth(k, fist) == readm10]
readm_round = [k for k in range(fist+1) if r_tenth(k, fist) == readm10]
morb_trunc = [k for k in range(fist+1) if t_pct(k, fist) == pct_fist_morbidity]
morb_round = [k for k in range(fist+1) if r_pct(k, fist) == pct_fist_morbidity]
assert drain_trunc == [39] and drain_round == []
assert readm_trunc == [2] and readm_round == []
assert morb_trunc == [7] and morb_round == []
readm_on_all = [k for k in range(n_total+1) if t_tenth(k, n_total) == readm10 or r_tenth(k, n_total) == readm10]
assert readm_on_all == []
morb_on_all = [k for k in range(n_total+1) if r_pct(k, n_total) == pct_fist_morbidity]
assert morb_on_all == [20]
all_morb_round = [k for k in range(n_total+1) if r_pct(k, n_total) == pct_morbidity]
all_morb_trunc = [k for k in range(n_total+1) if t_pct(k, n_total) == pct_morbidity]
assert all_morb_round == [59] and all_morb_trunc == [60]
col = [fist, n_total - fist]
s = Fraction(0)
for (n, p), c in zip(arms, counts):
    for j, o in enumerate([c, n - c]):
        s += Fraction(o*o, n*col[j])
chi2 = float(n_total*s - n_total)
p_chi2 = math.exp(-chi2/2)
assert 2.12 < chi2 < 2.14
assert 0.34 < p_chi2 < 0.35
print(counts, fist, drain_trunc, readm_trunc, morb_trunc, all_morb_round, all_morb_trunc, round(chi2, 3), round(p_chi2, 3))
