import math

width = 0.1  # Intrinsic half-power diameter in pc
pc_in_cm = 3.0857e18
crest_column = 1e22  # Hypothetical background-subtracted H2 column in cm^-2


def flat_radius(p):
    return width / (2 * math.sqrt(2 ** (2 / (p - 1)) - 1))


def column_fraction(radius, p):
    return (1 + (radius / flat_radius(p)) ** 2) ** (-(p - 1) / 2)


def sightline_factor(p):
    # Side-on, untruncated cylindrical Plummer profile with p > 1.
    return math.sqrt(math.pi) * math.gamma((p - 1) / 2) / math.gamma(p / 2)


def central_density(p):
    return crest_column / (sightline_factor(p) * flat_radius(p) * pc_in_cm)


def slope_for_radius(radius):
    return 1 + 2 * math.log(2) / math.log1p((width / (2 * radius)) ** 2)


for p in (1.5, 2.0, 2.5):
    assert math.isclose(column_fraction(width / 2, p), 0.5, rel_tol=1e-12)
    print(f'{p:.1f} {flat_radius(p):.6f} {sightline_factor(p):.6f} {central_density(p):.0f}')

radius_ratio = flat_radius(2.5) / flat_radius(1.5)
density_ratio = central_density(1.5) / central_density(2.5)
inner_columns = [column_fraction(width / 4, p) for p in (1.5, 2.5)]
contrast = inner_columns[1] - inner_columns[0]
assert math.isclose(contrast, 0.10805, abs_tol=5e-6)
print(f'{radius_ratio:.5f} {density_ratio:.5f}')
print(f'{inner_columns[0]:.5f} {inner_columns[1]:.5f} {contrast:.5f}')

h = 1e-4
analytic_derivative = 4 * math.log(2) / 3
numerical_derivative = (math.log(flat_radius(2 + h)) - math.log(flat_radius(2 - h))) / (2 * h)
assert math.isclose(numerical_derivative, analytic_derivative, abs_tol=1e-7)
print(f'{analytic_derivative:.6f}')

fiducial_radius = flat_radius(2)
for scale in (0.9, 1.1):
    target_radius = scale * fiducial_radius
    p = slope_for_radius(target_radius)
    assert math.isclose(flat_radius(p), target_radius, rel_tol=1e-12)
    print(f'{p:.5f}')
