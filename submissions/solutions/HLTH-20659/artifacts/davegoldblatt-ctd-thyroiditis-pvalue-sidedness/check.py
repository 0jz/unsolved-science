import math
from fractions import Fraction
ctd_total = 23
wk_pos_mean = 37.86
wk_pos_sd = 0.9
wk_neg_mean = 38.56
wk_neg_sd = 0.73
p_week_reported = 0.03
bw_pos_mean = 2790.71
bw_pos_sd = 257.17
bw_neg_mean = 3019.33
bw_neg_sd = 305.48
pct_pos_mean = 34.14
pct_pos_sd = 30.89
pct_neg_mean = 37.93
pct_neg_sd = 17.09
p_pct_reported = 0.36

import math
from fractions import Fraction

def t_upper(t, df, steps=4000):
    c = math.exp(math.lgamma((df + 1) / 2) - math.lgamma(df / 2)) / math.sqrt(df * math.pi)
    h = t / steps
    s = c + c * (1 + t * t / df) ** (-(df + 1) / 2)
    for i in range(1, steps):
        x = i * h
        s += (4 if i % 2 else 2) * c * (1 + x * x / df) ** (-(df + 1) / 2)
    return 0.5 - s * h / 3

def student(m1, s1, n1, m2, s2, n2):
    df = n1 + n2 - 2
    sp2 = ((n1 - 1) * s1 * s1 + (n2 - 1) * s2 * s2) / df
    return abs(m1 - m2) / math.sqrt(sp2 * (1 / n1 + 1 / n2)), df

def welch(m1, s1, n1, m2, s2, n2):
    v1, v2 = s1 * s1 / n1, s2 * s2 / n2
    return abs(m1 - m2) / math.sqrt(v1 + v2), (v1 + v2) ** 2 / (v1 * v1 / (n1 - 1) + v2 * v2 / (n2 - 1))

def min_two_sided(m1, s1, m2, s2, total):
    best = 1.0
    for n1 in range(2, total - 1):
        for test in (student, welch):
            t, df = test(m1, s1, n1, m2, s2, total - n1)
            best = min(best, 2 * t_upper(t, df))
    return best

def grim_ok(mean, n):
    m = Fraction(str(mean))
    k = round(m * n)
    return abs(Fraction(k, n) - m) <= Fraction(1, 200)

min_p_week = min(min_two_sided(wk_pos_mean, wk_pos_sd, wk_neg_mean, wk_neg_sd, ctd_total - 1), min_two_sided(wk_pos_mean, wk_pos_sd, wk_neg_mean, wk_neg_sd, ctd_total))
assert 0.050 < min_p_week < 0.054 and min_p_week > p_week_reported
min_p_week_edge = min_two_sided(wk_pos_mean - 0.005, wk_pos_sd - 0.005, wk_neg_mean + 0.005, wk_neg_sd - 0.005, ctd_total)
assert min_p_week_edge > 0.04 > p_week_reported
min_p_bw = min(min_two_sided(bw_pos_mean, bw_pos_sd, bw_neg_mean, bw_neg_sd, ctd_total - 1), min_two_sided(bw_pos_mean, bw_pos_sd, bw_neg_mean, bw_neg_sd, ctd_total))
assert 0.06 < min_p_bw < 0.07
min_p_pct = min(min_two_sided(pct_pos_mean, pct_pos_sd, pct_neg_mean, pct_neg_sd, ctd_total - 1), min_two_sided(pct_pos_mean, pct_pos_sd, pct_neg_mean, pct_neg_sd, ctd_total))
assert 0.68 < min_p_pct < 0.73 and min_p_pct > p_pct_reported + 0.3

pos_sizes = [n for n in range(2, ctd_total) if grim_ok(bw_pos_mean, n) and grim_ok(pct_pos_mean, n)]
neg_sizes = [n for n in range(2, ctd_total) if grim_ok(bw_neg_mean, n) and grim_ok(pct_neg_mean, n)]
assert pos_sizes == [7, 14, 21] and neg_sizes == [15]
assert all(a + b != ctd_total for a in pos_sizes for b in neg_sizes)
n_pos = pos_sizes[0]
assert n_pos + neg_sizes[0] == ctd_total - 1
assert grim_ok(wk_pos_mean, n_pos) and grim_ok(wk_neg_mean, ctd_total - n_pos) and not grim_ok(wk_neg_mean, neg_sizes[0])

rows = [(wk_pos_mean, wk_pos_sd, wk_neg_mean, wk_neg_sd), (bw_pos_mean, bw_pos_sd, bw_neg_mean, bw_neg_sd), (pct_pos_mean, pct_pos_sd, pct_neg_mean, pct_neg_sd)]
res = {}
for n_neg in (neg_sizes[0], ctd_total - n_pos):
    ps = []
    for (a, b, c, d) in rows:
        t, df = student(a, b, n_pos, c, d, n_neg)
        ps.append(t_upper(t, df))
    res[n_neg] = ps
assert round(res[15][0], 2) == p_week_reported and round(res[16][0], 2) == p_week_reported
assert 0.055 < 2 * res[16][0] < 0.07
assert res[16][1] < 0.05 < res[15][1]
assert 0.09 < 2 * res[16][1] < 0.11
assert abs(res[15][2] - p_pct_reported) < 0.01 and abs(res[16][2] - p_pct_reported) < 0.01
assert res[16][2] < 0.355 < res[15][2]
assert 2 * res[16][2] > 0.69
print(round(min_p_week, 4), round(min_p_week_edge, 4), round(min_p_bw, 4), round(min_p_pct, 4), pos_sizes, neg_sizes, [round(p, 4) for p in res[16]], [round(p, 4) for p in res[15]])
