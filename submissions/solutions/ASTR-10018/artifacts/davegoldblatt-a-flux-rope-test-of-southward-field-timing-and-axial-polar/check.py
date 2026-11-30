import math

FIRST_J0_ZERO = 2.404825557695773


def bessel_j(order, argument):
    return sum(
        (-1) ** term * (argument / 2) ** (2 * term + order)
        / (math.factorial(term) * math.factorial(term + order))
        for term in range(40)
    )


def field(x, z, handedness, axis_sign, radius=1.0, axial_field=20.0):
    radial_distance = math.hypot(x, z)
    if radial_distance == 0:
        return 0.0, axis_sign * axial_field, 0.0
    argument = FIRST_J0_ZERO * radial_distance / radius
    axial = axial_field * bessel_j(0, argument)
    azimuthal = handedness * axial_field * bessel_j(1, argument)
    return (
        axis_sign * azimuthal * z / radial_distance,
        axis_sign * axial,
        -axis_sign * azimuthal * x / radial_distance,
    )


positions = [index / 100 for index in range(-95, 96)]
case_a = [field(x, 0.30, 1, 1) for x in positions]
case_b = [field(x, 0.30, -1, -1) for x in positions]
case_c = [field(x, 0.30, -1, 1) for x in positions]
assert all(a[0] == b[0] and a[2] == b[2] and a[1] == -b[1]
           for a, b in zip(case_a, case_b))
assert all(a[2] == -c[2] for a, c in zip(case_a, case_c))
assert sum(a[2] * c[2] < 0 for a, c in zip(case_a, case_c)) == 190
assert case_a[0][2] > 0 > case_a[-1][2]
minimum_a, position_a = min((vector[2], x) for x, vector in zip(positions, case_a))
minimum_c, position_c = min((vector[2], x) for x, vector in zip(positions, case_c))
assert minimum_a == minimum_c and position_a == -position_c
assert math.isclose(minimum_a, -10.7664, abs_tol=0.0001)
assert position_a == 0.76
assert field(0.0, 0.0, 1, 1) == (0.0, 20.0, 0.0)
central_peak, central_position = max(
    (20.0 * bessel_j(1, FIRST_J0_ZERO * index / 10000), index / 10000)
    for index in range(10001)
)
assert math.isclose(central_peak, 11.6373, abs_tol=0.0001)
print(f'A {minimum_a:.2f} nT at {position_a:+.2f} R, C {minimum_c:.2f} nT at {position_c:+.2f} R')
print(f'Central crossing peak {central_peak:.2f} nT at {central_position:.4f} R')
