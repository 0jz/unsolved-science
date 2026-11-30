import math

LOG_10 = math.log(10)


def low_mass_moment(characteristic_mass, width, order, lower, upper):
    center = math.log10(characteristic_mass) + order * width**2 * LOG_10
    scale = width * math.sqrt(math.pi / 2) * math.exp((center / width)**2 / 2)
    denominator = math.sqrt(2) * width
    left = (math.log10(lower) - center) / denominator
    right = (math.log10(upper) - center) / denominator
    return scale * (math.erf(right) - math.erf(left))


def high_mass_moment(order):
    exponent = order - 1.35
    return (100**exponent - 1) / (exponent * LOG_10)


def total_mass(characteristic_mass, width):
    return low_mass_moment(characteristic_mass, width, 1, 0.01, 1) + high_mass_moment(1)


mass_a, width_a, width_b = 0.08, 0.70, 0.60
target = total_mass(mass_a, width_a)
lower, upper = 0.01, 0.20
assert total_mass(lower, width_b) > target > total_mass(upper, width_b)
for _ in range(60):
    midpoint = (lower + upper) / 2
    if total_mass(midpoint, width_b) > target:
        lower = midpoint
    else:
        upper = midpoint
mass_b = (lower + upper) / 2

counts = []
for characteristic_mass, width in ((mass_a, width_a), (mass_b, width_b)):
    stars = low_mass_moment(characteristic_mass, width, 0, 0.075, 1) + high_mass_moment(0)
    brown_dwarfs = low_mass_moment(characteristic_mass, width, 0, 0.01, 0.075)
    counts.append((stars, brown_dwarfs))
    print(f'{characteristic_mass:.5f} {total_mass(characteristic_mass, width):.5f} '
          f'{stars:.3f} {brown_dwarfs:.3f} {brown_dwarfs / stars:.3f}')

(stars_a, brown_dwarfs_a), (stars_b, brown_dwarfs_b) = counts
assert abs(total_mass(mass_b, width_b) - target) < 1e-10
assert abs(stars_b / stars_a - 1) < 0.004
assert 1.47 < brown_dwarfs_a / brown_dwarfs_b < 1.48
assert 1.47 < (brown_dwarfs_a / stars_a) / (brown_dwarfs_b / stars_b) < 1.49
