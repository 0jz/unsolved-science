import math
from fractions import Fraction
n_total = 917
n_complications = 159
overall_pct = 17.3
share_onc_pct = 54.4
share_deg_pct = 39.8
inc_trauma_pct = 22.2
inc_inf_pct = 19.2
inc_onc_pct = 18.4
inc_deg_pct = 15.3

import math
def ok(c, n, pct):
    t10 = round(pct * 10)
    return (2 * t10 - 1) * n <= 2000 * c < (2 * t10 + 1) * n
assert ok(n_complications, n_total, overall_pct)
sols = []
for n_onc in range(1, n_total):
    if not ok(n_onc, n_total, share_onc_pct):
        continue
    for n_deg in range(1, n_total - n_onc):
        if not ok(n_deg, n_total, share_deg_pct):
            continue
        rest = n_total - n_onc - n_deg
        for c_onc in range(n_onc + 1):
            if not ok(c_onc, n_onc, inc_onc_pct):
                continue
            for c_deg in range(n_deg + 1):
                if not ok(c_deg, n_deg, inc_deg_pct):
                    continue
                c_rest = n_complications - c_onc - c_deg
                for n_tr in range(1, rest):
                    n_inf = rest - n_tr
                    for c_tr in range(0, c_rest + 1):
                        c_inf = c_rest - c_tr
                        if ok(c_tr, n_tr, inc_trauma_pct) and ok(c_inf, n_inf, inc_inf_pct):
                            sols.append((n_tr, c_tr, n_inf, c_inf, n_onc, c_onc, n_deg, c_deg))
assert sols == [(27, 6, 26, 5, 499, 92, 365, 56)]
n_tr, c_tr, n_inf, c_inf, n_onc, c_onc, n_deg, c_deg = sols[0]
assert n_tr + n_inf == 53 and c_tr + c_inf == 11
groups = [(n_tr, c_tr), (n_inf, c_inf), (n_onc, c_onc), (n_deg, c_deg)]
p = n_complications / n_total
chi2 = sum(n * (c / n - p) ** 2 for n, c in groups) / (p * (1 - p))
p_value = math.erfc(math.sqrt(chi2 / 2)) + math.sqrt(2 * chi2 / math.pi) * math.exp(-chi2 / 2)
expected_small = [n * p for n, c in groups[:2]]
assert 1.9 < chi2 < 2.0 and chi2 < 7.815
assert 0.55 < p_value < 0.61
assert all(4.4 < e < 4.8 for e in expected_small)
rest_n, rest_c = n_tr + n_inf, c_tr + c_inf
groups3 = [(rest_n, rest_c), (n_onc, c_onc), (n_deg, c_deg)]
chi2_3 = sum(n * (c / n - p) ** 2 for n, c in groups3) / (p * (1 - p))
p_value_3 = math.exp(-chi2_3 / 2)
assert 9.0 < rest_n * p < 9.4
assert 1.85 < chi2_3 < 1.88 and chi2_3 < 5.991
assert 0.38 < p_value_3 < 0.40
print(sols[0], round(chi2, 3), round(p_value, 3), [round(e, 2) for e in expected_small])
print('merged trauma+infectious', rest_c, '/', rest_n, round(chi2_3, 3), round(p_value_3, 3))
