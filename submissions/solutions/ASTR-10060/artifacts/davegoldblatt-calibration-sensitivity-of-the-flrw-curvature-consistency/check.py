import math


def expansion(z, matter, curvature):
    return math.sqrt(matter * (1 + z)**3 + curvature * (1 + z)**2 + 1 - matter - curvature)


def distance(z, matter, curvature, intervals=2000):
    step = z / intervals
    integral = 1 / expansion(0, matter, curvature) + 1 / expansion(z, matter, curvature)
    for i in range(1, intervals):
        weight = 4 if i % 2 else 2
        integral += weight / expansion(i * step, matter, curvature)
    radial = integral * step / 3
    radius_factor = math.sqrt(abs(curvature))
    if curvature > 0:
        return math.sinh(radius_factor * radial) / radius_factor
    if curvature < 0:
        return math.sin(radius_factor * radial) / radius_factor
    return radial


def inferred_curvature(z, matter, curvature, hubble_bias=0.0, step=1e-4):
    d = distance(z, matter, curvature)
    d_prime = (distance(z + step, matter, curvature) - distance(z - step, matter, curvature)) / (2 * step)
    e = expansion(z, matter, curvature) * (1 + hubble_bias)
    return ((e * d_prime)**2 - 1) / d**2


def symmetric_bias_limit(coefficient, tolerance):
    scaled_tolerance = tolerance / coefficient
    return scaled_tolerance / (math.sqrt(1 + scaled_tolerance) + 1)


matter = 0.3
injected_bias = 0.01
curvature_tolerance = 0.01
coefficients = []
shifts = []
for z in (0.5, 1.0, 2.0):
    assert abs(inferred_curvature(z, matter, 0.1) - 0.1) < 1e-6
    d = distance(z, matter, 0.0)
    coefficient = 1 / d**2
    baseline = inferred_curvature(z, matter, 0.0)
    shift = inferred_curvature(z, matter, 0.0, injected_bias) - baseline
    exact_shift = ((1 + injected_bias)**2 - 1) * coefficient
    assert abs(shift - exact_shift) < 1e-6
    limit = symmetric_bias_limit(coefficient, curvature_tolerance)
    shift_at_limit = inferred_curvature(z, matter, 0.0, limit) - baseline
    assert abs(shift_at_limit - curvature_tolerance) < 1e-6
    coefficients.append(coefficient)
    shifts.append(shift)
    print(f'z={z:g} d={d:.6f} curvature shift={shift:.6f} H bias limit={limit:.5%}')

contrast_coefficient = coefficients[0] - coefficients[-1]
contrast = shifts[0] - shifts[-1]
contrast_limit = symmetric_bias_limit(contrast_coefficient, curvature_tolerance)
assert abs(contrast - 0.0201 * contrast_coefficient) < 1e-6
assert abs(((1 + contrast_limit)**2 - 1) * contrast_coefficient - curvature_tolerance) < 1e-12
print(f'z=0.5 minus z=2 contrast={contrast:.6f} shared H bias limit={contrast_limit:.5%}')
