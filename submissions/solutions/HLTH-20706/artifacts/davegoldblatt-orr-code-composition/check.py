import math
from fractions import Fraction
n_patients = 25
pub_orr_num = 13
pub_met_num = 13
pub_met_den = 21
pub_ci_lo = 31
pub_ci_hi = 72
or_mr_ids = [1, 2, 5, 7, 9, 15, 19, 20, 24, 25]
or_pr_ids = [12, 13, 14]
or_sd_ids = [3, 4, 6, 8, 10, 17, 18, 21, 22]
or_pd_ids = [11, 16, 23]
best_mr_ids = [1, 2, 5, 7, 9, 12, 15, 19, 20, 24, 25]
best_pr_ids = [13, 14]
met_cr_ids = [1, 5, 7, 9, 14, 19, 20, 24, 25]
met_pr_ids = [2, 12, 13, 15]
met_sd_ids = [4, 6, 8, 18, 21, 22]
met_pd_ids = [11, 23]
met_unrated_ids = [3, 10, 16, 17]
pre_pr_ids = [1, 14, 15]
pre_mr_ids = [9]
pre_sd_ids = [2, 6, 7, 8, 10, 24, 25]
pre_pd_ids = [3, 4, 5, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23]
table1_pr = 4
table1_sd = 7
table1_pd = 14
table1_stage_m = 21

import math
ids = set(range(1, n_patients + 1))
or_resp = set(or_mr_ids) | set(or_pr_ids)
assert set(or_mr_ids) | set(or_pr_ids) | set(or_sd_ids) | set(or_pd_ids) == ids
assert len(or_mr_ids) + len(or_pr_ids) + len(or_sd_ids) + len(or_pd_ids) == n_patients
met_resp = set(met_cr_ids) | set(met_pr_ids)
met_rated = met_resp | set(met_sd_ids) | set(met_pd_ids)
assert met_rated | set(met_unrated_ids) == ids
assert len(met_rated) == pub_met_den and len(met_resp) == pub_met_num
assert len(or_resp) == pub_orr_num
assert or_resp == met_resp
assert set(met_unrated_ids).isdisjoint(or_resp)
best_resp = set(best_mr_ids) | set(best_pr_ids)
assert best_resp == or_resp
strict_or = len(or_pr_ids)
strict_best = len(best_pr_ids)
assert (len(or_mr_ids), strict_or) == (10, 3)
assert (len(best_mr_ids), strict_best) == (11, 2)
moved = set(or_pr_ids) - set(best_pr_ids)
assert moved == {12} and 12 in best_mr_ids
pre = [pre_pr_ids, pre_mr_ids, pre_sd_ids, pre_pd_ids]
assert set().union(*map(set, pre)) == ids and sum(len(x) for x in pre) == n_patients
assert len(pre_sd_ids) == table1_sd and len(pre_pd_ids) == table1_pd
assert len(pre_pr_ids) == table1_pr - 1 and len(pre_pr_ids) + len(pre_mr_ids) == table1_pr
assert pub_met_den == table1_stage_m
def tail_ge(k, n, p):
    return sum(math.comb(n, i) * p**i * (1 - p)**(n - i) for i in range(k, n + 1))
def solve(k, n, target):
    lo, hi = 0.0, 1.0
    for _ in range(60):
        mid = (lo + hi) / 2
        if tail_ge(k, n, mid) < target:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2
def cp(k, n):
    lower = 0.0 if k == 0 else solve(k, n, 0.025)
    upper = 1.0 if k == n else solve(k + 1, n, 0.975)
    return lower, upper
incl_lo, incl_hi = cp(pub_orr_num, n_patients)
strict_lo, strict_hi = cp(strict_or, n_patients)
best_lo, best_hi = cp(strict_best, n_patients)
assert abs(100 * incl_lo - pub_ci_lo) < 1 and abs(100 * incl_hi - pub_ci_hi) < 1
assert 0.02 < strict_lo < 0.03 and 0.30 < strict_hi < 0.33
assert 0.005 < best_lo < 0.015 and 0.25 < best_hi < 0.27
assert abs(strict_or / n_patients - 0.12) < 1e-12
assert abs(strict_best / n_patients - 0.08) < 1e-12
print('with MR codes', pub_orr_num, '/', n_patients, round(100 * incl_lo, 1), round(100 * incl_hi, 1))
print('OR column PR only (conditional on MR below PR)', strict_or, '/', n_patients, round(100 * strict_lo, 1), round(100 * strict_hi, 1))
print('Best R column PR only (conditional on MR below PR)', strict_best, '/', n_patients, round(100 * best_lo, 1), round(100 * best_hi, 1))
print('enrolment PR in rows', len(pre_pr_ids), 'MR in rows', len(pre_mr_ids), 'PR in characteristics table', table1_pr)
