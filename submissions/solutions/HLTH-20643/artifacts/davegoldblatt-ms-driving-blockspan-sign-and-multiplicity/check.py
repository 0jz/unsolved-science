import math
from fractions import Fraction
n_pwms = 97
n_rows = 30
n_outcomes = 4
alpha = 0.05
r_table_accidents = 0.28
r_table_nde = 0.23
r_table_dss = 0.23
r_abstract_dss = -0.23
p_abstract_accidents = 0.01
p_abstract_nde = 0.05
starred_r = [0.21, -0.21, -0.24, -0.21, 0.22, 0.28, 0.23, 0.23, -0.21, 0.25]
dss_pwms = 18.82
dss_controls = 13.6
span_bwd_pwms = 8.5
span_bwd_controls = 8.6

import math

def p_two(t, df, steps=4000):
    t = abs(t)
    c = math.exp(math.lgamma((df + 1) / 2) - math.lgamma(df / 2)) / math.sqrt(df * math.pi)
    h = t / steps
    s = c + c * (1 + t * t / df) ** (-(df + 1) / 2)
    for i in range(1, steps):
        x = i * h
        s += (4 if i % 2 else 2) * c * (1 + x * x / df) ** (-(df + 1) / 2)
    return 1 - 2 * s * h / 3

def p_from_r(r, n):
    df = n - 2
    return p_two(r * math.sqrt(df) / math.sqrt(1 - r * r), df)

def r_needed(p_target, n):
    lo, hi = 0.01, 0.99
    for _ in range(50):
        mid = (lo + hi) / 2
        if p_from_r(mid, n) > p_target:
            lo = mid
        else:
            hi = mid
    return hi

p_acc = p_from_r(r_table_accidents, n_pwms)
p_acc_low_r = p_from_r(r_table_accidents - 0.005, n_pwms)
p_nde = p_from_r(r_table_nde, n_pwms)
p_nde_low_r = p_from_r(r_table_nde - 0.005, n_pwms)
p_nde_high_r = p_from_r(r_table_nde + 0.005, n_pwms)
assert 0.005 < p_acc < 0.006 and round(p_acc, 2) == p_abstract_accidents
assert p_acc < p_acc_low_r < 0.007 and round(p_acc_low_r, 2) == p_abstract_accidents
assert 0.021 < p_nde < 0.026
assert 0.019 < p_nde_high_r < p_nde < p_nde_low_r < 0.03 < p_abstract_nde
n_min = min(n for n in range(10, n_pwms + 1) if p_from_r(r_table_nde, n) < alpha)
assert 72 <= n_min <= 76
r_star_edge = min(abs(r) for r in starred_r) + 0.005
n_min_star = min(n for n in range(10, n_pwms + 1) if p_from_r(r_star_edge, n) < alpha)
assert 82 <= n_min_star <= 86 and n_min_star > n_min
n_cells = n_rows * n_outcomes
expected_by_chance = alpha * n_cells
tail_at_least_starred = sum(math.comb(n_cells, k) * alpha ** k * (1 - alpha) ** (n_cells - k) for k in range(len(starred_r), n_cells + 1))
r_crit_unadjusted = r_needed(alpha, n_pwms)
r_crit_bonferroni = r_needed(alpha / n_cells, n_pwms)
assert n_cells == 120 and abs(expected_by_chance - 6) < 1e-9 and len(starred_r) == 10
assert 0.06 < tail_at_least_starred < 0.10
assert 0.195 < r_crit_unadjusted < 0.205 < min(abs(r) for r in starred_r)
assert 0.34 < r_crit_bonferroni < 0.36
assert max(abs(r) for r in starred_r) < r_crit_bonferroni
assert r_abstract_dss == -r_table_dss
assert dss_pwms > dss_controls and span_bwd_pwms < span_bwd_controls
assert min(r_table_accidents, r_table_nde, r_table_dss) > 0
print(round(p_acc, 4), round(p_acc_low_r, 4), round(p_nde, 4), round(p_nde_high_r, 4), round(p_nde_low_r, 4), n_min, n_min_star, round(tail_at_least_starred, 3), round(r_crit_unadjusted, 3), round(r_crit_bonferroni, 3))
