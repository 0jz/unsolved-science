import math
from fractions import Fraction
n_total = 537
n_repair = 306
n_replacement = 231
group_n = [145, 247, 145]
repair_rate_pct = [76.6, 59.1, 33.8]
surv_repair_pct = [95.87, 94.82, 81.14]
surv_replacement_pct = [88.33, 94.29, 71.1]
reop_repair_pct = [23.6, 9.6, 8.7]

from fractions import Fraction
def matching(n, pct):
    return [k for k in range(n + 1) if abs(Fraction(100 * k, n) - Fraction(str(pct))) < Fraction(1, 20)]
cands = [matching(n, p) for n, p in zip(group_n, repair_rate_pct)]
assert all(len(c) == 1 for c in cands)
repair = [c[0] for c in cands]
replacement = [n - r for n, r in zip(group_n, repair)]
assert sum(group_n) == n_total
assert repair == [111, 146, 49] and sum(repair) == n_repair
assert replacement == [34, 101, 96] and sum(replacement) == n_replacement
def composite(weights, values):
    return sum(w * v for w, v in zip(weights, values)) / sum(weights)
own_repair = composite(repair, surv_repair_pct)
own_replacement = composite(replacement, surv_replacement_pct)
own_gap = own_repair - own_replacement
gap_total_std = composite(group_n, surv_repair_pct) - composite(group_n, surv_replacement_pct)
gap_repair_std = own_repair - composite(repair, surv_replacement_pct)
gap_replacement_std = composite(replacement, surv_repair_pct) - own_replacement
shares = [(own_gap - g) / own_gap for g in (gap_replacement_std, gap_total_std, gap_repair_std)]
stratum_gaps = [a - b for a, b in zip(surv_repair_pct, surv_replacement_pct)]
assert abs(own_repair - 93.01) < 0.01 and abs(own_replacement - 83.78) < 0.01
assert abs(own_gap - 9.23) < 0.01
assert abs(gap_total_std - 4.99) < 0.01
assert abs(gap_repair_std - 4.60) < 0.01 and abs(gap_replacement_std - 5.51) < 0.01
assert 0.40 < shares[0] < 0.41 and 0.45 < shares[1] < 0.47 and 0.50 < shares[2] < 0.51
assert all(abs(g - t) < 0.001 for g, t in zip(stratum_gaps, [7.54, 0.53, 10.04]))
assert abs(repair[0] / n_repair - 0.363) < 0.001 and abs(replacement[2] / n_replacement - 0.416) < 0.001
assert abs(repair[2] / n_repair - 0.160) < 0.001 and abs(replacement[0] / n_replacement - 0.147) < 0.001
reop_fit = [len(matching(n, p)) for n, p in zip(repair, reop_repair_pct)]
assert reop_fit == [0, 1, 0]
print(repair, replacement)
print(round(own_gap, 2), round(gap_total_std, 2), round(gap_repair_std, 2), round(gap_replacement_std, 2), [round(s, 3) for s in shares])
print('integer fits for stated reoperation rates over reconstructed repair counts', reop_fit)
