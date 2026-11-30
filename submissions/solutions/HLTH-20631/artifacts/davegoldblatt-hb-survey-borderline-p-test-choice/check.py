import math
from fractions import Fraction
n_lt = 28
n_nonlt = 24
lt_yes = [16, 4, 8, 13, 21, 10, 16, 14, 8, 15, 4, 9, 10, 8, 22, 6]
nonlt_yes = [7, 6, 10, 5, 9, 14, 11, 3, 14, 7, 2, 15, 3, 6, 15, 8]
printed_p = [0.043, 0.328, 0.322, 0.053, 0.006, 0.102, 0.415, 0.004, 0.03, 0.075, 0.503, 0.028, 0.053, 0.772, 0.202, 0.334]

import math
from fractions import Fraction

# column order: Table 3 (infiltrated, contact, no, conduit, venous graft, gore-tex, autologous, heterologous)
# then Table 4 (PV thrombectomy, PV reconstruction, PV substitution, IVC thrombectomy,
# cavectomy+substitution, cavectomy+reconstruction, autologous graft, heterologous graft)
N = n_lt + n_nonlt

def chi2_stat(a, c, yates):
    b = n_lt - a
    d = n_nonlt - c
    diff = abs(a * d - b * c)
    if yates:
        diff = max(diff - N / 2, 0)
    return N * diff * diff / (n_lt * n_nonlt * (a + c) * (b + d))

def p1(chi2):
    return math.erfc(math.sqrt(chi2 / 2))

def fisher(a, c):
    k = a + c
    lo = max(0, k - n_nonlt)
    hi = min(k, n_lt)
    w = {x: math.comb(k, x) * math.comb(N - k, n_lt - x) for x in range(lo, hi + 1)}
    tot = math.comb(N, n_lt)
    assert sum(w.values()) == tot
    two = Fraction(sum(v for v in w.values() if v <= w[a]), tot)
    lower = Fraction(sum(v for x, v in w.items() if x <= a), tot)
    upper = Fraction(sum(v for x, v in w.items() if x >= a), tot)
    return two, min(Fraction(1), 2 * min(lower, upper))

assert len(lt_yes) == len(nonlt_yes) == len(printed_p) == 16
pearson = [p1(chi2_stat(a, c, False)) for a, c in zip(lt_yes, nonlt_yes)]
max_gap = max(abs(p - q) for p, q in zip(pearson, printed_p))
assert max_gap < 0.0011

nominal = [i for i, q in enumerate(printed_p) if q < 0.05]
assert nominal == [0, 4, 7, 8, 11]
border = (0, 8, 11)
yates = {i: p1(chi2_stat(lt_yes[i], nonlt_yes[i], True)) for i in nominal}
nm1 = {i: p1(chi2_stat(lt_yes[i], nonlt_yes[i], False) * (N - 1) / N) for i in border}
f_two = {i: fisher(lt_yes[i], nonlt_yes[i])[0] for i in border}
f_dbl = {i: fisher(lt_yes[i], nonlt_yes[i])[1] for i in border}
alpha = Fraction(1, 20)

# continuity correction: all three borderline results exceed 0.05, the two graft results do not
assert all(0.055 < yates[i] < 0.085 for i in border)
assert yates[4] < 0.02 and yates[7] < 0.02
# N-1 chi-square: all three stay below 0.05
assert 0.044 < nm1[0] < 0.046 and 0.031 < nm1[8] < 0.033 and 0.029 < nm1[11] < 0.031
# Fisher, probability-ordered two-sided: only the IVC-resection column exceeds 0.05
assert Fraction(54, 1000) < f_two[0] < Fraction(545, 10000)
assert Fraction(48, 1000) < f_two[8] < Fraction(49, 1000)
assert Fraction(4997, 100000) < f_two[11] < alpha
assert [i for i in border if f_two[i] > alpha] == [0]
# Fisher, doubled smaller tail: all three exceed 0.05
assert 0.079 < float(f_dbl[0]) < 0.081
assert 0.058 < float(f_dbl[8]) < 0.060
assert 0.055 < float(f_dbl[11]) < 0.056
assert min(pearson) > 0.05 / len(printed_p)

# denominator context: Table 4 option counts per question versus group sizes
assert sum(lt_yes[8:11]) == 27 and sum(nonlt_yes[8:11]) == 23
assert sum(lt_yes[11:14]) == 27 and sum(nonlt_yes[11:14]) == 24

share_lt = lt_yes[0] / n_lt
share_nonlt = nonlt_yes[0] / n_nonlt
assert abs(share_lt - 0.5714) < 0.001 and abs(share_nonlt - 0.2917) < 0.001
print([round(p, 4) for p in pearson])
print({i: round(v, 4) for i, v in yates.items()}, {i: round(v, 4) for i, v in nm1.items()})
print({i: round(float(v), 5) for i, v in f_two.items()}, {i: round(float(v), 4) for i, v in f_dbl.items()})
