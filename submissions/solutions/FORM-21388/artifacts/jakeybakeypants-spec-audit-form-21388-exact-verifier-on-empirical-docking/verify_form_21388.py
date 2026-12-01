import math
import random

# Stdlib-only demo (no numpy). Synthetic data stands in for a D3R GC4 BACE-1
# style task: rank ligands by predicted affinity and compare against measured
# affinity. FORM-21388 is tier1_formal / exact_numeric_verifier, but the real
# task is an empirical ranking comparison (AutoDock-GPU vs MM-GBSA) and the spec
# fixes none of: metric, tie handling, sign convention, hidden holdout.

random.seed(7)
n = 30


def avg_ranks(x):
    idx = sorted(range(len(x)), key=lambda i: x[i])
    r = [0.0] * len(x)
    i = 0
    while i < len(idx):
        j = i
        while j + 1 < len(idx) and x[idx[j + 1]] == x[idx[i]]:
            j += 1
        avg = (i + j) / 2.0 + 1.0
        for k in range(i, j + 1):
            r[idx[k]] = avg
        i = j + 1
    return r


def ord_ranks(x):
    # ordinal ranking: ties broken by input (file) order
    idx = sorted(range(len(x)), key=lambda i: (x[i], i))
    r = [0.0] * len(x)
    for pos, i in enumerate(idx):
        r[i] = pos + 1.0
    return r


def pearson(a, b, summer=sum):
    ma = summer(a) / len(a)
    mb = summer(b) / len(b)
    sab = summer((u - ma) * (v - mb) for u, v in zip(a, b))
    saa = summer((u - ma) ** 2 for u in a)
    sbb = summer((v - mb) ** 2 for v in b)
    if saa == 0 or sbb == 0:
        return float('nan')
    return sab / math.sqrt(saa * sbb)


# Synthetic measured pIC50, listed in ascending order (a common file layout).
pic50 = [round(4.0 + 0.1 * i, 3) for i in range(n)]
truth_ranks = avg_ranks(pic50)

print('=== Exploit 1: constant predictor + unspecified tie handling ===')
const = [0.0] * n  # carries zero information
rho_ordinal = pearson(ord_ranks(const), truth_ranks)
rho_average = pearson(avg_ranks(const), truth_ranks)
print('constant-score Spearman, ordinal tie-break :', rho_ordinal)
print('constant-score Spearman, average ranks     :', rho_average)
assert rho_ordinal == 1.0
assert math.isnan(rho_average)
print('Same input scores perfect or undefined depending on an unstated convention.')

print()
print('=== Exploit 2: sign convention (docking energies, lower = better) ===')
dock = [-1.2 * p + random.gauss(0, 0.8) for p in pic50]  # a correct predictor
anti = [-d for d in dock]  # inverted: ranks strong binders as weakest
rho_correct = pearson(avg_ranks(dock), truth_ranks)
rho_anti = pearson(avg_ranks(anti), truth_ranks)
thr = 0.5
print('correct energy-like scores raw rho:', round(rho_correct, 3))
print('inverted scores raw rho            :', round(rho_anti, 3))
print('check rho>=0.5      : correct passes?', rho_correct >= thr, '| inverted passes?', rho_anti >= thr)
print('check abs(rho)>=0.5 : correct passes?', abs(rho_correct) >= thr, '| inverted passes?', abs(rho_anti) >= thr)
assert rho_correct < -thr and rho_anti > thr
assert abs(rho_anti) >= thr
print('A raw-rho check rejects the correct ranking; an abs-rho check accepts the anti-predictor.')

print()
print('=== Exploit 3: public reference labels, no hidden holdout ===')
rho_leak = pearson(avg_ranks(pic50), truth_ranks)
print('submitting the reference affinities as predictions -> rho =', rho_leak)
assert rho_leak == 1.0
print('Perfect score with no docking or MM-GBSA computation at all.')

print()
print('=== Exploit 4: float summation order vs zero-approximation claim ===')
raw = [-1.2 * p + random.gauss(0, 0.8) for p in pic50]
diff = 0
trials = 300
for _ in range(trials):
    perm = raw[:]
    random.shuffle(perm)
    t = pic50[:]
    a = pearson(perm, t, summer=sum)
    b = pearson(perm, t, summer=math.fsum)
    if a != b:
        diff += 1
print('Pearson (naive sum vs fsum) bitwise-unequal in', diff, 'of', trials, 'trials')
print('Pearson/Spearman involves sqrt of irrational values, so a zero-approximation exact check on this empirical metric is ill-defined.')

print()
print('RESULT: FORM-21388 has a formal/exact tier but an empirical ranking task with no pinned metric, ties, sign, or holdout; the verifier can be gamed or gives contradictory verdicts.')
