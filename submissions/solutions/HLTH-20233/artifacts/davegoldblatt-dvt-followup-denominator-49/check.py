import math
from fractions import Fraction
n_patients = 140
overall_pct = 35.0
distal_pct = 53.1
proximal_pct = 10.2
outcome_pcts = [40.82, 16.3, 26.53, 10.2]
outcome_decimals = [2, 1, 2, 2]

def fitting(p, d, dec):
    tol = 0.5 * 10 ** (-dec) + 1e-9
    return [k for k in range(d + 1) if abs(100.0 * k / d - p) < tol]

dvt = fitting(overall_pct, n_patients, 1)
assert dvt == [49]
n_dvt = dvt[0]
assert distal_pct / 100 * n_patients > n_dvt
distal = fitting(distal_pct, n_dvt, 1)
proximal = fitting(proximal_pct, n_dvt, 1)
assert distal == [26] and proximal == [5]
n_distal, n_prox = distal[0], proximal[0]
n_rest = n_dvt - n_distal - n_prox
assert n_rest == 18
candidates = [n_prox, n_rest, n_distal, n_dvt, n_patients]
fit = {d: [fitting(p, d, dec) for p, dec in zip(outcome_pcts, outcome_decimals)] for d in candidates}
assert fit[n_dvt] == [[20], [8], [13], [5]]
assert all(c == [] for d in candidates if d != n_dvt for c in fit[d])
unchanged, recanalized, mixed_to_distal, distal_to_mixed = [c[0] for c in fit[n_dvt]]
described = unchanged + recanalized + mixed_to_distal + distal_to_mixed
assert described == 46 and n_dvt - described == 3
literal_need = unchanged + recanalized + distal_to_mixed
assert literal_need == 33 and literal_need - n_distal == 7
assert unchanged + distal_to_mixed == 25 <= n_distal
# unit caveat: a multiple of 49 fits the same percentages
double_fit = [fitting(p, 2 * n_dvt, dec) for p, dec in zip(outcome_pcts, outcome_decimals)]
assert double_fit == [[40], [16], [26], [10]]
print(n_dvt, n_distal, n_prox, n_rest, fit[n_dvt], described, literal_need)
