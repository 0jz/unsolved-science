import math
from fractions import Fraction
n_students = 27
pct_before = [52, 74, 85]
pct_after = [11, 15, 15]

import math
def k_for(p, n): return [k for k in range(n + 1) if (200*k + n)//(2*n) == p]
before = []
after = []
for p in pct_before:
    ks = k_for(p, n_students)
    assert len(ks) == 1
    before.append(ks[0])
for p in pct_after:
    ks = k_for(p, n_students)
    assert len(ks) == 1
    after.append(ks[0])
assert before == [14, 20, 23] and after == [3, 4, 4]
all_pcts = sorted(set(pct_before + pct_after))
fits = [n for n in range(1, 61) if all(k_for(p, n) for p in all_pcts)]
assert min(fits) == n_students and 46 in fits and 54 in fits
min_switchers = []
worst_p = []
worst_tables = []
for b0, a0 in zip(before, after):
    d = b0 - a0
    cmax = min(a0, n_students - b0)
    assert cmax + d <= b0
    ps = []
    for c in range(cmax + 1):
        m = 2*c + d
        ps.append(min(1.0, 2*sum(math.comb(m, i) for i in range(c + 1))/2**m))
    assert max(ps) == ps[-1]
    min_switchers.append(d)
    worst_p.append(ps[-1])
    worst_tables.append((cmax + d, cmax))
assert min_switchers == [11, 16, 19]
assert worst_tables == [(14, 3), (20, 4), (23, 4)]
assert 0.0127 < worst_p[0] < 0.0128
assert 0.00154 < worst_p[1] < 0.00155
assert 0.00031 < worst_p[2] < 0.00032
assert 3*max(worst_p) < 0.05
print(before, after, min_switchers, worst_tables, [round(p, 5) for p in worst_p], round(3*max(worst_p), 4))
