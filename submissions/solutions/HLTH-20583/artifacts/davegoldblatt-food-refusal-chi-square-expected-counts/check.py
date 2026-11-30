import math
from fractions import Fraction
physical = [26, 58, 40, 21, 0, 0]
end_of_life = [14, 11, 22, 20, 14, 16]
ethical = [0, 23, 0, 11, 0, 0]
mental_cognitive = [18, 34, 20, 18, 12, 13]
modes = [0, 3, 0, 0, 0, 0]
row_totals = [145, 97, 34, 115]
col_totals = [58, 129, 82, 70, 26, 29]
grand_total = 394
rule_minimum = 5
table4_p_ethical_loss_of_appetite = 0.005
table4_p_ethical_self_determination = 0.15
table4_p_ethical_autonomy = 0.159
table4_p_end_of_life_loss_of_appetite = 1.0

from fractions import Fraction
from math import comb, erfc, sqrt
rows = [physical, end_of_life, ethical, mental_cognitive]
assert [sum(r) for r in rows] == row_totals
assert [sum(r[j] for r in rows) + modes[j] for j in range(6)] == col_totals
assert sum(row_totals) + sum(modes) == grand_total == 394
n4 = grand_total - sum(modes)
col4 = [col_totals[j] - modes[j] for j in range(6)]
exp4 = [[Fraction(rt * ct, n4) for ct in col4] for rt in row_totals]
small4 = [(i, j) for i in range(4) for j in range(6) if exp4[i][j] < rule_minimum]
assert n4 == 391
assert small4 == [(2, 4), (2, 5)]
assert exp4[2][4] == Fraction(52, 23) and exp4[2][5] == Fraction(58, 23)
assert min(min(r) for r in exp4) == Fraction(52, 23)
contrib = [[float((rows[i][j] - exp4[i][j]) ** 2 / exp4[i][j]) for j in range(6)] for i in range(4)]
chi2 = sum(sum(r) for r in contrib)
df = (4 - 1) * (6 - 1)
zero_part = sum(contrib[i][j] for i in range(4) for j in range(6) if rows[i][j] == 0)
zero_share = zero_part / chi2
assert df == 15 and 101.0 < chi2 < 102.3
assert 0.35 < zero_share < 0.385
all_totals = row_totals + [sum(modes)]
exp5 = [[Fraction(rt * ct, grand_total) for ct in col_totals] for rt in all_totals]
small5 = sum(1 for r in exp5 for e in r if e < rule_minimum)
assert small5 == 8
def fisher_two_sided(a, r, c, n):
    lo = max(0, r + c - n)
    den = comb(n, r)
    pm = [Fraction(comb(c, k) * comb(n - c, r - k), den) for k in range(lo, min(r, c) + 1)]
    assert sum(pm) == 1
    return float(sum(p for p in pm if p <= pm[a - lo]))
def pearson_2x2_p(a, r, c, n):
    x = n * (a * n - r * c) ** 2 / (r * (n - r) * c * (n - c))
    return erfc(sqrt(x / 2))
f_sd = fisher_two_sided(ethical[4], row_totals[2], col4[4], n4)
f_au = fisher_two_sided(ethical[5], row_totals[2], col4[5], n4)
f_la = fisher_two_sided(ethical[0], row_totals[2], col4[0], n4)
f_eol_la = fisher_two_sided(end_of_life[0], row_totals[1], col4[0], n4)
assert abs(f_sd - table4_p_ethical_self_determination) < 0.002
assert abs(f_au - table4_p_ethical_autonomy) < 0.002
assert abs(f_la - table4_p_ethical_loss_of_appetite) < 0.001
assert abs(f_eol_la - table4_p_end_of_life_loss_of_appetite) < 1e-9
c_sd = pearson_2x2_p(ethical[4], row_totals[2], col4[4], n4)
c_au = pearson_2x2_p(ethical[5], row_totals[2], col4[5], n4)
assert 0.095 < c_sd < 0.112 and 0.076 < c_au < 0.092
print('expected Ethical x Self-determination', float(exp4[2][4]))
print('expected Ethical x Autonomy', float(exp4[2][5]))
print('cells below rule (4x6):', len(small4), 'of 24; (5x6):', small5, 'of 30')
print('chi2', round(chi2, 2), 'df', df, 'share from dash cells', round(zero_share, 3))
print('Fisher two-sided: Self-determination', round(f_sd, 4), 'Autonomy', round(f_au, 4), 'Loss of appetite', round(f_la, 4), 'End-of-life x Loss of appetite', round(f_eol_la, 4))
print('uncorrected 2x2 chi-square p: Self-determination', round(c_sd, 3), 'Autonomy', round(c_au, 3))
