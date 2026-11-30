"""Certified ten-sink star. All arithmetic, including the power enclosures, is exact."""
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import isqrt

P = F(31, 32)
MASS = F(1, 2**64)
LIGHT_WEIGHT = F(1, 2**62)
HEIGHT = P/4
PRECISION = 180
quarter = [(F(1), F(0)), (F(3, 5), F(4, 5)), (F(0), F(1)), (F(-4, 5), F(3, 5))]
polygon = quarter + [(-x, -y) for x, y in quarter]
N = len(polygon)


@cache
def power_bounds(x):
    """Enclose x^(31/32) in an interval of width 2^-PRECISION."""
    scaled = x**31 * (1 << (32*PRECISION))
    root = scaled.numerator // scaled.denominator
    for _ in range(5):
        root = isqrt(root)
    assert root**32 <= scaled < (root+1)**32
    return F(root, 1 << PRECISION), F(root+1, 1 << PRECISION)


def sqnorm(points):
    return sum(x for x, _ in points)**2 + sum(y for _, y in points)**2


assert len(set(polygon)) == N and sqnorm(polygon) == 0
assert all(x*x+y*y == 1 for x, y in polygon)
assert LIGHT_WEIGHT**32 == MASS**31 and LIGHT_WEIGHT*HEIGHT == P*MASS
parent_lo, parent_hi = power_bounds(2+N*MASS)
heavy_lo = (parent_lo-N*P*MASS)/2
heavy_hi = (parent_hi-N*P*MASS)/2
assert 0 < heavy_lo <= heavy_hi < 1 and 0 < HEIGHT < 1


def certify(heavy, light, transverse_sq):
    """Prove split slack strictly positive, except for mandatory equalities."""
    size = heavy + light
    if size <= 1 or size == N+2:
        # Empty and singleton norms are exact. Full balance holds by the definition of heavy_lo/hi's enclosed axis.
        return
    longitudinal = light*P*MASS
    transverse = LIGHT_WEIGHT**2*(1-HEIGHT**2)*transverse_sq
    if heavy == 0:
        upper = longitudinal**2 + transverse
    elif heavy == 1:
        upper = 1 + 2*heavy_hi*longitudinal + longitudinal**2 + transverse
    else:
        axis = parent_hi - (N-light)*P*MASS
        assert parent_lo - (N-light)*P*MASS > 0
        upper = axis**2 + transverse
    lower, _ = power_bounds(heavy+light*MASS)
    assert upper < lower**2, (heavy, light, transverse_sq)


total = 0
for size in range(N+1):
    for subset in combinations(polygon, size):
        for heavy in (0, 1, 1, 2):
            certify(heavy, size, sqnorm(subset))
            total += 1
assert total == 2**(N+2)
# A separate cardinality-only certificate uses the minimum rational chord.
delta_sq = min((x-u)**2+(y-v)**2 for (x,y),(u,v) in combinations(polygon, 2))
def chord_bound(k):
    return k*k - F(k*(k-1), 2)*delta_sq
for k in range(N+1):
    bound = min(chord_bound(k), chord_bound(N-k))
    for heavy in range(3):
        certify(heavy, k, bound)
print(f"Degree {N+3} in R^4: verified all {total} subsets and {3*(N+1)} cardinality classes with exact power intervals.")
