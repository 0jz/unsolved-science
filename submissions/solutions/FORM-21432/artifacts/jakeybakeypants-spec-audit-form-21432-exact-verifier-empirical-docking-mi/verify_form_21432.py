import math
import random
from fractions import Fraction

# FORM-21432 audit: the source paper is an EMPIRICAL docking / activity-prediction
# benchmark (D3R Grand Challenge 3, ICM). The catalog assigns tier1_formal +
# exact_numeric_verifier with 'zero approximation'. This script uses only the
# standard library and demonstrates three consequences of that mismatch.

def ranks(v):
    idx = sorted(range(len(v)), key=lambda i: v[i])
    r = [0.0] * len(v)
    i = 0
    while i < len(v):
        j = i
        while j + 1 < len(v) and v[idx[j + 1]] == v[idx[i]]:
            j += 1
        avg = (i + j) / 2 + 1
        for k in range(i, j + 1):
            r[idx[k]] = avg
        i = j + 1
    return r

def pearson(a, b):
    n = len(a)
    ma = sum(a) / n
    mb = sum(b) / n
    sab = sum((x - ma) * (y - mb) for x, y in zip(a, b))
    saa = sum((x - ma) ** 2 for x in a)
    sbb = sum((y - mb) ** 2 for y in b)
    return sab / math.sqrt(saa * sbb)

def spearman(a, b):
    return pearson(ranks(a), ranks(b))

rng = random.Random(7)

# ---- Part 1: 'zero approximation' is ill-defined for floating-point metrics ----
# Pose deviations (RMSD-like terms) summed in different orders give different
# bit patterns, so exact equality rejects the same scientific answer.
vals = [rng.uniform(-1, 1) * 10.0 ** rng.randint(-6, 6) for _ in range(3000)]
sums = set()
for _ in range(20):
    v = vals[:]
    rng.shuffle(v)
    s = 0.0
    for x in v:
        s += x
    sums.add(s)
ref = math.fsum(vals)
print('Part1: distinct float sums over 20 orderings of identical data =', len(sums))
print('Part1: spread =', max(sums) - min(sums), ' fsum reference =', ref)
assert len(sums) > 1

# ---- Part 2: memorisation passes any public-set metric, no held-out blind set ----
D = 6
w = [rng.gauss(0, 1) for _ in range(D)]

def make(n, start):
    out = []
    for k in range(n):
        x = [rng.gauss(0, 1) for _ in range(D)]
        y = sum(a * b for a, b in zip(w, x)) + rng.gauss(0, 0.3)
        out.append((start + k, x, y))
    return out

public = make(150, 0)
fresh = make(150, 10000)

table = {i: y for i, x, y in public}

def memorizer(i):
    return table.get(i, rng.random())

mem_pub = spearman([memorizer(i) for i, x, y in public], [y for i, x, y in public])
mem_new = spearman([memorizer(i) for i, x, y in fresh], [y for i, x, y in fresh])

# honest per-feature slope model fitted on public data
slopes = []
for d in range(D):
    xs = [x[d] for i, x, y in public]
    ys = [y for i, x, y in public]
    mx = sum(xs) / len(xs)
    my = sum(ys) / len(ys)
    cov = sum((a - mx) * (b - my) for a, b in zip(xs, ys))
    var = sum((a - mx) ** 2 for a in xs)
    slopes.append(cov / var)

def honest(x):
    return sum(a * b for a, b in zip(slopes, x))

hon_new = spearman([honest(x) for i, x, y in fresh], [y for i, x, y in fresh])
print('Part2: memorizer Spearman public = %.4f, fresh = %.4f' % (mem_pub, mem_new))
print('Part2: honest model Spearman fresh = %.4f' % hon_new)
assert abs(mem_pub - 1.0) < 1e-12
assert abs(mem_new) < 0.3
assert hon_new > 0.7

# ---- Part 3: the stated exact criterion binds to no problem-specific claim ----
# 'Exact algebraic/numeric verification with zero approximation' names no target
# quantity, dataset, or threshold. A tautology passes it exactly.
tautology_ok = (Fraction(1, 3) * 3 == 1) and (Fraction(2, 7) + Fraction(5, 7) == 1)
spec_fields_binding_to_docking = 0
print('Part3: unrelated exact identity accepted =', tautology_ok,
      '; criteria fields naming a docking/activity target =', spec_fields_binding_to_docking)
assert tautology_ok

print('CONCLUSION: exact tier is mismatched with an empirical benchmark; float exactness is ill-defined, '
      'public-set metrics are memorisable (1.0 vs ~0 on fresh), and the criteria are satisfiable by a tautology.')
