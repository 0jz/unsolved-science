import math
from fractions import Fraction
mean_all_h = 9.17
sem_all_h = 2.24
mean_trim_h = 6.15
sem_trim_h = 0.7
n_excluded = 2
mean_2009_row_h = 9.17
pm_2009_row_h = 2.24

from fractions import Fraction as F
import math
m_all = F(str(mean_all_h)); s_all = F(str(sem_all_h))
m_tr = F(str(mean_trim_h)); s_tr = F(str(sem_trim_h)); k = n_excluded
# same statistic printed on the 2009 and 2010 rows
assert (mean_2009_row_h, pm_2009_row_h) == (mean_all_h, sem_all_h)
def excl_mean(n):
    return (m_all*n - m_tr*(n-k))/k
slope = (m_all - m_tr)/k
assert slope == F(151, 100)
assert all(excl_mean(n) == m_tr + slope*n for n in range(4, 500))
# share of total sum of squares that is scatter among retained patients
def within_share(n, sample_sd):
    if sample_sd:
        return ((n-k)*(n-k-1)*s_tr**2) / (n*(n-1)*s_all**2)
    return ((n-k)*s_tr)**2 / ((n*s_all)**2)
cap = (s_tr/s_all)**2
assert cap == F(25, 256)
assert all(within_share(n, c) < cap for n in range(4, 3000) for c in (True, False))
min_share_outside = 1 - cap
assert abs(float(min_share_outside) - 0.90234375) < 1e-12
# worst-case rounding of the two displayed SEMs
cap_rounding = (F(75, 100)/F(2235, 1000))**2
assert F(112, 1000) < cap_rounding < F(113, 1000)
# illustrative witness only: n_w is NOT a packet value
n_w = 14
mo = excl_mean(n_w)
assert mo == F(2729, 100)
ss_tot = n_w*(n_w-1)*s_all**2
ss_ret = (n_w-k)*(n_w-k-1)*s_tr**2
between = (n_w-k)*(m_tr-m_all)**2
resid = ss_tot - ss_ret - between - k*(mo-m_all)**2
assert resid == F(824096, 10000)
half_gap = math.sqrt(float(resid)/2)
lo, hi = float(mo)-half_gap, float(mo)+half_gap
assert 20.8 < lo < 20.9 and 33.7 < hi < 33.8
assert abs(float(ss_ret/ss_tot) - 0.0708) < 0.0001
print('excluded-pair mean = 6.15 + 1.51*n h; retained-scatter cap =', float(cap))
print('witness n=14: pair mean', float(mo), 'h; values about', round(lo, 1), 'and', round(hi, 1), 'h')
