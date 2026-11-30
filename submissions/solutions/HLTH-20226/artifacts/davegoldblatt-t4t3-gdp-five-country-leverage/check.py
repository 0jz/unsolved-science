import math
from fractions import Fraction
gdp_usd = [35614, 65147, 12131, 17387, 9026]
gdp_pct_world = [282, 516, 96, 138, 71]
t4t3_considered_pct = [43, 59, 39, 32, 24]

from fractions import Fraction
import math
# row order: Italy, Denmark, Romania, Poland, Bulgaria
x, y = gdp_pct_world, t4t3_considered_pct
assert len(x) == len(y) == len(gdp_usd) == 5

def ranks(v):
    s = sorted(v)
    assert len(set(v)) == len(v)
    return [s.index(a) for a in v]

def sums(xs, ys):
    mx, my = sum(xs) / len(xs), sum(ys) / len(ys)
    sxy = sum((a - mx) * (b - my) for a, b in zip(xs, ys))
    sxx = sum((a - mx) ** 2 for a in xs)
    syy = sum((b - my) ** 2 for b in ys)
    return sxy, sxx, syy

def pearson(xs, ys):
    sxy, sxx, syy = sums(xs, ys)
    return sxy / math.sqrt(sxx * syy)

def perms(items):
    if len(items) <= 1:
        return [list(items)]
    return [[items[i]] + rest for i in range(len(items)) for rest in perms(items[:i] + items[i + 1:])]

def spearman_exact(xs, ys):
    n = len(xs)
    rx, ry = ranks(xs), ranks(ys)
    d2 = sum((a - b) ** 2 for a, b in zip(rx, ry))
    dmax = n * (n * n - 1) // 3
    assert 2 * d2 < dmax
    allp = perms(list(range(n)))
    dist = [sum((p[i] - i) ** 2 for i in range(n)) for p in allp]
    one = sum(1 for d in dist if d <= d2)
    two = sum(1 for d in dist if d <= d2 or d >= dmax - d2)
    rho = 1 - Fraction(6 * d2, n * (n * n - 1))
    return d2, rho, Fraction(one, len(allp)), Fraction(two, len(allp))

# alignment check: both GDP columns agree
assert ranks(gdp_usd) == ranks(x)
world_lo = max(u / ((p + 0.5) / 100) for u, p in zip(gdp_usd, x))
world_hi = min(u / ((p - 0.5) / 100) for u, p in zip(gdp_usd, x))
assert world_lo < world_hi and 12620 < world_lo < 12627 and 12634 < world_hi < 12641

d2, rho, p_one, p_two = spearman_exact(x, y)
assert d2 == 2 and rho == Fraction(9, 10)
assert p_one == Fraction(5, 120) and p_two == Fraction(10, 120)
r_full = pearson(x, y)
sxy, sxx, syy = sums(x, y)
slope_full = sxy / sxx
assert 0.925 < r_full < 0.931
assert abs(slope_full - 0.0661) < 0.0002

drop = lambda v, i: v[:i] + v[i + 1:]
loo = [pearson(drop(x, i), drop(y, i)) for i in range(5)]
assert loo.index(min(loo)) == 1  # Denmark
assert 0.730 < loo[1] < 0.742
assert all(0.92 < loo[i] < 0.997 for i in (0, 2, 3, 4))
loo_rank = [spearman_exact(drop(x, i), drop(y, i)) for i in range(5)]
assert [t[1] for t in loo_rank] == [Fraction(4, 5), Fraction(4, 5), Fraction(1), Fraction(1), Fraction(4, 5)]
assert [t[2] for t in loo_rank] == [Fraction(1, 6), Fraction(1, 6), Fraction(1, 24), Fraction(1, 24), Fraction(1, 6)]

x4, y4 = drop(x, 1), drop(y, 1)
sxy4, sxx4, syy4 = sums(x4, y4)
slope_no_dk = sxy4 / sxx4
assert abs(slope_no_dk - 0.0652) < 0.0002 and abs(slope_full - slope_no_dk) < 0.002
dk_pred = sum(y4) / 4 + slope_no_dk * (x[1] - sum(x4) / 4)
assert 58.5 < dk_pred < 58.6 and 0 < y[1] - dk_pred < 0.5
rss_full = syy - sxy ** 2 / sxx
rss_no_dk = syy4 - sxy4 ** 2 / sxx4
assert 95.7 < rss_full < 95.8 and 95.7 < rss_no_dk < 95.8
dk_ss_share = (x[1] - sum(x) / 5) ** 2 / sxx
assert 0.64 < dk_ss_share < 0.65
print(float(rho), float(p_one), float(p_two), round(r_full, 3), [round(v, 3) for v in loo])
print([(float(t[1]), float(t[2])) for t in loo_rank])
print(round(slope_full, 4), round(slope_no_dk, 4), round(dk_pred, 1), round(rss_full, 1), round(rss_no_dk, 1), round(dk_ss_share, 2))
