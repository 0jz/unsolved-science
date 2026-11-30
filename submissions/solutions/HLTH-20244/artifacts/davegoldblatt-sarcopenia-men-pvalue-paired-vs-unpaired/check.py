import math
from fractions import Fraction
n_cohort = 224
n_men = 38
n_women = 186
men_pre_pct = 63
men_post_pct = 89
women_pre_pct = 45
women_post_pct = 57
p_men_reported = 0.014
p_women_reported = 0.006

from fractions import Fraction as F
from math import comb, erfc, sqrt
def counts(pct, n):
    return [k for k in range(n + 1) if F(2 * pct - 1, 2) <= F(100 * k, n) < F(2 * pct + 1, 2)]
def chi_p(x):
    return erfc(sqrt(x / 2))
def mcnemar_exact(b, c):
    n = b + c
    return min(1.0, 2 * sum(comb(n, i) for i in range(min(b, c) + 1)) / 2**n)
def fisher_two_sided(x1, n1, x2, n2):
    K = x1 + x2
    N = n1 + n2
    w = {x: comb(K, x) * comb(N - K, n1 - x) for x in range(max(0, n1 - (N - K)), min(K, n1) + 1)}
    return float(F(sum(v for v in w.values() if v <= w[x1]), sum(w.values())))
def pearson_p(x1, n1, x2, n2):
    K = x1 + x2
    N = n1 + n2
    return chi_p(N * (x1 * (n2 - x2) - x2 * (n1 - x1))**2 / (n1 * n2 * K * (N - K)))
assert n_men + n_women == n_cohort
men_pre, men_post = counts(men_pre_pct, n_men), counts(men_post_pct, n_men)
women_pre, women_post = counts(women_pre_pct, n_women), counts(women_post_pct, n_women)
assert men_pre == [24] and men_post == [34]
assert women_pre == [83, 84] and women_post == [106]
pre, post = men_pre[0], men_post[0]
net = post - pre
at_risk = n_men - pre
paired = [(c + net, c) for c in range(pre + 1) if c + net <= at_risk]
assert paired == [(10, 0), (11, 1), (12, 2), (13, 3), (14, 4)]
min_new_share = F(paired[0][0], at_risk)
min_persist = pre - paired[-1][1]
assert min_new_share == F(5, 7) and min_persist == 20
p_exact = [mcnemar_exact(b, c) for b, c in paired]
p_chi = [chi_p((b - c)**2 / (b + c)) for b, c in paired]
p_chi_cc = [chi_p((abs(b - c) - 1)**2 / (b + c)) for b, c in paired]
assert [round(p, 3) for p in p_exact] == [0.002, 0.006, 0.013, 0.021, 0.031]
assert all(round(p, 3) != p_men_reported for p in p_exact + p_chi + p_chi_cc)
p_fisher_men = fisher_two_sided(pre, n_men, post, n_men)
assert 0.0135 < p_fisher_men < 0.0140 and round(p_fisher_men, 3) == p_men_reported
p_women_pearson = [pearson_p(k, n_women, women_post[0], n_women) for k in women_pre]
p_women_fisher = [fisher_two_sided(k, n_women, women_post[0], n_women) for k in women_pre]
assert all(p > 0.015 for p in p_women_pearson + p_women_fisher)
women_witness = []
for wpre in women_pre:
    net_w = women_post[0] - wpre
    for c in range(wpre + 1):
        b = c + net_w
        if b <= n_women - wpre and round(chi_p(net_w**2 / (b + c)), 3) == p_women_reported:
            women_witness.append((wpre, b, c))
assert (84, 43, 21) in women_witness
print('men counts', pre, post, 'paired tables', paired)
print('exact McNemar', [round(p, 4) for p in p_exact], 'unpaired Fisher', round(p_fisher_men, 5))
print('min share of at-risk men newly sarcopenic', float(min_new_share))
print('women unpaired Pearson', [round(p, 4) for p in p_women_pearson], 'paired witnesses', women_witness)
