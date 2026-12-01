import math
import random
from fractions import Fraction


def ranks(x):
    order = sorted(range(len(x)), key=lambda i: x[i])
    r = [0.0] * len(x)
    i = 0
    while i < len(order):
        j = i
        while j + 1 < len(order) and x[order[j + 1]] == x[order[i]]:
            j += 1
        avg = (i + j) / 2.0 + 1.0
        for k in range(i, j + 1):
            r[order[k]] = avg
        i = j + 1
    return r


def pearson(a, b):
    n = len(a)
    ma = sum(a) / n
    mb = sum(b) / n
    sa = math.sqrt(sum((v - ma) ** 2 for v in a))
    sb = math.sqrt(sum((v - mb) ** 2 for v in b))
    if sa == 0 or sb == 0:
        return float('nan')
    return sum((u - ma) * (v - mb) for u, v in zip(a, b)) / (sa * sb)


def spearman(a, b):
    return pearson(ranks(a), ranks(b))


def rmse(a, b):
    return math.sqrt(sum((u - v) ** 2 for u, v in zip(a, b)) / len(a))


print('FORM-21366 spec audit: tier1_formal / exact_numeric_verifier vs an empirical docking benchmark')
print('(all data below is synthetic; stdlib only)')

# ---------------------------------------------------------------
# A. Zero-approximation float verification of a contact-based score is ill-defined
# ---------------------------------------------------------------
rng = random.Random(1)
terms = [rng.uniform(-1, 1) * 10.0 ** rng.randint(-8, 8) for _ in range(2000)]
exact_val = float(sum(Fraction(v) for v in terms))
distinct = set()
matches = 0
trials = 50
for _ in range(trials):
    t = terms[:]
    rng.shuffle(t)
    s = 0.0
    for v in t:
        s += v
    distinct.add(s)
    if s == exact_val:
        matches += 1
print('A) same 2000 contact terms, %d summation orders: %d distinct float scores' % (trials, len(distinct)))
print('   orders bit-identical to exact rational sum: %d/%d' % (matches, trials))
print('   spread max-min = %.3e' % (max(distinct) - min(distinct)))
assert len(distinct) > 1

# ---------------------------------------------------------------
# B. Label-lookup table passes every exact check with zero scientific content
# ---------------------------------------------------------------
rng = random.Random(7)
n = 36
truth = [rng.gauss(-8.0, 1.5) for _ in range(n)]
leaked = list(truth)
rho_b = spearman(leaked, truth)
err_b = rmse(leaked, truth)
print('B) memorised-label predictor: Spearman=%.6f RMSE=%.6f (no docking, no contacts)' % (rho_b, err_b))
assert rho_b == 1.0 and err_b == 0.0

# ---------------------------------------------------------------
# C. Seed search: a zero-skill noise predictor looks strong on one small set
# ---------------------------------------------------------------
best = -2.0
best_seed = None
vals = []
for seed in range(2000):
    r2 = random.Random(seed)
    pred = [r2.random() for _ in range(n)]
    rho = spearman(pred, truth)
    vals.append(rho)
    if rho > best:
        best = rho
        best_seed = seed
mean = sum(vals) / len(vals)
print('C) 2000 pure-noise predictors on n=%d: mean rho=%.3f, best rho=%.3f (seed %d)' % (n, mean, best, best_seed))
assert abs(mean) < 0.05 and best > 0.45

# fresh data: the seed-picked predictor falls back to chance
r2 = random.Random(best_seed)
pred = [r2.random() for _ in range(n)]
rng2 = random.Random(99)
fresh_rhos = []
for _ in range(200):
    fresh = [rng2.gauss(-8.0, 1.5) for _ in range(n)]
    fresh_rhos.append(spearman(pred, fresh))
fm = sum(fresh_rhos) / len(fresh_rhos)
print('   same predictor on 200 fresh sets: mean rho=%.3f' % fm)
assert abs(fm) < 0.1

# ---------------------------------------------------------------
# D. Tie-handling ambiguity: constant predictor has undefined rank correlation
# ---------------------------------------------------------------
const = [0.0] * n
rho_c = spearman(const, truth)
print('D) constant predictor Spearman = %r (undefined; verifier policy unspecified)' % (rho_c,))
assert math.isnan(rho_c)

print('RESULT: the tier1_formal/exact criteria name no theorem or scoring rule. Float exactness is')
print('order-dependent, lookup predictors score perfectly, seed-picked noise looks skilled, and ties are undefined.')
