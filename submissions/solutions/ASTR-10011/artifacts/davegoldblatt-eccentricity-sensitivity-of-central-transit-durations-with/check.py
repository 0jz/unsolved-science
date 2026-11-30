from math import asin, degrees, pi, sin, sqrt


def band_fraction(eccentricity, tolerance):
    if not 0 <= eccentricity < 1 or not 0 < tolerance < 1:
        raise ValueError('Require 0 <= eccentricity < 1 and 0 < tolerance < 1')
    if eccentricity == 0:
        return 1.0

    duration_factor = sqrt(1 - eccentricity**2)
    lower = max(-1.0, (duration_factor / (1 + tolerance) - 1) / eccentricity)
    upper = min(1.0, (duration_factor / (1 - tolerance) - 1) / eccentricity)
    angle_term = asin(upper) - asin(lower)
    weight_term = eccentricity * (sqrt(1 - lower**2) - sqrt(1 - upper**2))
    return (angle_term + weight_term) / pi


def midpoint_fraction(eccentricity, tolerance, points=200_000):
    duration_factor = sqrt(1 - eccentricity**2)
    accepted_weight = 0.0
    total_weight = 0.0
    for index in range(points):
        omega = 2 * pi * (index + 0.5) / points
        weight = 1 + eccentricity * sin(omega)
        duration_ratio = duration_factor / weight
        total_weight += weight
        if abs(duration_ratio - 1) <= tolerance:
            accepted_weight += weight
    return accepted_weight / total_weight


tolerance = 0.03
for eccentricity in (0.0, 0.03, 0.1, 0.3):
    fraction = band_fraction(eccentricity, tolerance)
    assert abs(fraction - midpoint_fraction(eccentricity, tolerance)) < 0.00003
    print(f'e={eccentricity:g}, fraction in band={fraction:.4f}')

upper_squared = (1 + tolerance)**2
full_coverage_limit = (upper_squared - 1) / (upper_squared + 1)
assert band_fraction(0.99 * full_coverage_limit, tolerance) == 1.0
assert band_fraction(1.01 * full_coverage_limit, tolerance) < 1.0
print(f'All orientations are in band through e={full_coverage_limit:.7f}')

eccentricity = 0.3
duration_factor = sqrt(1 - eccentricity**2)
first_angle = asin((duration_factor - 1) / eccentricity)
for omega in (pi - first_angle, first_angle + 2 * pi):
    duration_ratio = duration_factor / (1 + eccentricity * sin(omega))
    assert abs(duration_ratio - 1) < 1e-12
    print(f'Circular-duration orientation: {degrees(omega):.2f} degrees')
