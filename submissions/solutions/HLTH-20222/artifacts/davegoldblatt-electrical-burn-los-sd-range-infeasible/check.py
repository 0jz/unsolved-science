import math
from fractions import Fraction
n_all = 1399
n_elec = 74
pct_elec = 5.3
los_mean = 18.6
los_sd = 7.3
los_lo = 1
los_hi = 80
tbsa_mean = 9.9
tbsa_sd = 12.9
tbsa_lo = 1
tbsa_hi = 65

import math
n = n_elec
assert round(100*n/n_all, 1) == pct_elec
def min_ss(mu, a, b): return (b - mu)**2 + (mu - a)**2 + (2*mu - a - b)**2/(n - 2)
def max_ss(mu, a, b): return n*(b - mu)*(mu - a)
def grid(m): return [m - 0.05 + 0.001*i for i in range(101)]
m_rest = (n*los_mean - los_lo - los_hi)/(n - 2)
assert los_lo < m_rest < los_hi
los_min_pop_sd = min(math.sqrt(min_ss(mu, los_lo, los_hi)/n) for mu in grid(los_mean))
los_min_samp_sd_at_mean = math.sqrt(min_ss(los_mean, los_lo, los_hi)/(n - 1))
los_max_samp_sd = max(math.sqrt(max_ss(mu, los_lo, los_hi)/(n - 1)) for mu in grid(los_mean))
assert 7.44 < los_min_pop_sd < 7.46
assert 7.49 < los_min_samp_sd_at_mean < 7.51
assert los_min_pop_sd > los_sd + 0.05
los_sd_if_sem = (los_sd - 0.05)*math.sqrt(n)
assert 33.0 < los_max_samp_sd < 33.2
assert los_sd_if_sem > 62 and los_sd_if_sem > 1.8*los_max_samp_sd
tbsa_lo_bound = min(math.sqrt(min_ss(mu, tbsa_lo, tbsa_hi)/n) for mu in grid(tbsa_mean))
tbsa_hi_bound = max(math.sqrt(max_ss(mu, tbsa_lo, tbsa_hi)/(n - 1)) for mu in grid(tbsa_mean))
assert 6.4 < tbsa_lo_bound < 6.6 and 22.2 < tbsa_hi_bound < 22.5
assert tbsa_lo_bound < tbsa_sd - 0.05 and tbsa_sd + 0.05 < tbsa_hi_bound
assert (tbsa_sd - 0.05)*math.sqrt(n) > tbsa_hi_bound
print(round(los_min_pop_sd, 3), round(los_min_samp_sd_at_mean, 3), round(los_max_samp_sd, 2), round(los_sd_if_sem, 1), round(tbsa_lo_bound, 2), round(tbsa_hi_bound, 2))
