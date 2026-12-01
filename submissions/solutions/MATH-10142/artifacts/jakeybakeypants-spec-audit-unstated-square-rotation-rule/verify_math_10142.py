from fractions import Fraction as F
from math import isqrt


def ceil_sqrt(n):
    r = isqrt(n)
    return r + (r * r < n)


def audit(k):
    n = k * k + 1
    side = k + F(3, 4)
    base = k - 2
    # Retain all but the upper-right 2-by-2 block of the k-by-k grid.
    # Every retained cell ends at or before base in at least one coordinate.
    retained_count = base * k + 2 * base
    assert retained_count + 5 == n
    # In local coordinates the replacement box is [0, t]^2.
    t = side - base
    center = t / 2
    radius = F(3, 4)
    assert t >= 2 and radius <= center
    # Four axis-aligned unit squares occupy the corners. Check the
    # minimum L1 distance from the center to each closed corner square.
    # The diamond sits inside the box and misses their interiors.
    for x in (F(0), t - 1):
        for y in (F(0), t - 1):
            dx = max(x - center, center - (x + 1), 0)
            dy = max(y - center, center - (y + 1), 0)
            assert dx + dy >= radius
    # The diamond is a square with squared side length 2*radius**2.
    # Scaling it down about its center yields a rotated unit square.
    assert 2 * radius * radius == F(9, 8) > 1
    # For axis-aligned packing, two lower-left corners with the same
    # pair of coordinate floors would give interior overlap. Thus a
    # box of side s contains at most floor(s)**2 squares; a grid attains it.
    axis_side = ceil_sqrt(n)
    axis_waste = axis_side ** 2 - n
    free_waste_upper = side ** 2 - n
    gap_lower = axis_waste - free_waste_upper
    assert axis_waste == 2 * k
    assert free_waste_upper == F(3, 2) * k - F(7, 16)
    assert gap_lower == F(k, 2) + F(7, 16)
    print(f'n={n}: axis-only optimum waste={axis_waste}; rotation-allowed optimum waste <= {free_waste_upper}; gap >= {gap_lower}')


for k in (2, 3, 10, 100, 1000000):
    audit(k)
print('For every integer k >= 2, on n=k^2+1: gap >= k/2 + 7/16, and rotation-allowed waste / axis-only waste <= 3/4 - 7/(32*k).')
