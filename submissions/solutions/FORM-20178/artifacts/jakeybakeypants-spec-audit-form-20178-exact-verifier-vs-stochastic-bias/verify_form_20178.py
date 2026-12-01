import math
import random

# Pure-stdlib repro (no numpy/scipy needed).
# FORM-20178 is about structural bias (SB) in metaheuristics: a statistical,
# distributional property of stochastic algorithms, usually detected with a
# two-sided test such as Kolmogorov-Smirnov on final positions.
# The catalog nevertheless assigns tier1_formal / exact_numeric_verifier with
# 'zero approximation'. No sample size, alpha, seed policy or effect size is
# fixed, so any empirical SB verdict is gameable.


def ks_stat_uniform(xs):
    xs = sorted(xs)
    n = len(xs)
    d = 0.0
    for i, x in enumerate(xs):
        d = max(d, (i + 1) / n - x, x - i / n)
    return d


def ks_pvalue(d, n):
    sn = math.sqrt(n)
    lam = (sn + 0.12 + 0.11 / sn) * d
    if lam < 1e-9:
        return 1.0
    s = 0.0
    for k in range(1, 101):
        s += 2.0 * (-1) ** (k - 1) * math.exp(-2.0 * k * k * lam * lam)
    return min(1.0, max(0.0, s))


EXPONENT = 1.05  # 'biased algorithm': x = u**1.05 (mild structural bias toward 0)


def run_unbiased(seed, n):
    r = random.Random(seed)
    return [r.random() for _ in range(n)]


def run_biased(seed, n):
    r = random.Random(seed)
    return [r.random() ** EXPONENT for _ in range(n)]


def verdict(xs, alpha=0.05):
    d = ks_stat_uniform(xs)
    p = ks_pvalue(d, len(xs))
    return p < alpha, p, d


# Exact (analytic) bias size of the biased algorithm: sup |x^(1/e) - x|
grid_d = max(abs((i / 100000.0) ** (1.0 / EXPONENT) - i / 100000.0) for i in range(100001))
print('Exact sup-norm CDF deviation of the biased algorithm: %.5f' % grid_d)
print('The bias is real and nonzero, so the correct verdict is always BIASED.')
print()

# 1) Sample-size dependence: same algorithms, same alpha, different N
SEEDS = 400
N_small = 200
fp_small = sum(1 for s in range(SEEDS) if verdict(run_unbiased(s, N_small))[0])
pass_biased_small = sum(1 for s in range(SEEDS) if not verdict(run_biased(s, N_small))[0])
print('N=%d, %d seeds:' % (N_small, SEEDS))
print('  unbiased flagged as biased (false positive): %d/%d = %.3f' % (fp_small, SEEDS, fp_small / SEEDS))
print('  biased algorithm declared structurally unbiased (false negative): %d/%d = %.3f' % (pass_biased_small, SEEDS, pass_biased_small / SEEDS))

N_big = 20000
SEEDS_BIG = 10
det_big = sum(1 for s in range(SEEDS_BIG) if verdict(run_biased(s, N_big))[0])
print('N=%d, %d seeds: biased algorithm detected in %d/%d' % (N_big, SEEDS_BIG, det_big, SEEDS_BIG))
print()

# 2) Fixed-seed gaming: a submitter who knows the verifier seed range can grind
bad_seed_for_unbiased = None
for s in range(SEEDS):
    flag, p, d = verdict(run_unbiased(s, N_small))
    if flag:
        bad_seed_for_unbiased = (s, p)
        break
good_seed_for_biased = None
best = (-1.0, None)
for s in range(SEEDS):
    flag, p, d = verdict(run_biased(s, N_small))
    if p > best[0]:
        best = (p, s)
good_seed_for_biased = best
print('Seed grinding at N=%d:' % N_small)
print('  truly unbiased algorithm is certified BIASED at seed %s (p=%.4f)' % (bad_seed_for_unbiased[0], bad_seed_for_unbiased[1]))
print('  truly biased algorithm gets p=%.4f (looks perfectly unbiased) at seed %d' % (good_seed_for_biased[0], good_seed_for_biased[1]))
print()

needed_n = (1.36 / grid_d) ** 2
print('Approx. N needed to reach 5%% KS threshold for this bias: %.0f' % needed_n)
print('Verdict flips with N, seed and alpha, none of which the spec fixes;')
print('an exact_numeric_verifier with zero approximation cannot adjudicate this.')

# Hard assertions so the proof is machine-checkable
assert fp_small >= 1, 'expected at least one false positive among unbiased seeds'
assert pass_biased_small / SEEDS > 0.8, 'biased algorithm should usually pass at small N'
assert det_big >= 9, 'biased algorithm should be detected at large N'
assert bad_seed_for_unbiased is not None
assert good_seed_for_biased[0] > 0.2
print('\nPROOF OK: verdict on structural bias is determined by unspecified N/seed/alpha, not by the algorithm.')
