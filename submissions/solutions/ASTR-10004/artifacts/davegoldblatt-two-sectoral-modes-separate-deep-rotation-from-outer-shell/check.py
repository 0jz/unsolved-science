import math
from fractions import Fraction


def ledoux_factor(degree):
    # Kelvin displacement is proportional to grad(r**degree * Y_degree,m).
    radial = Fraction(degree)
    horizontal = Fraction(1)
    inertia = radial**2 + degree * (degree + 1) * horizontal**2
    return (inertia - 2 * radial * horizontal - horizontal**2) / inertia


period_a = 10 * 3600 + 33 * 60 + 34
period_b = period_a + 60
rate_a = math.tau / period_a
rate_b = math.tau / period_b
shell_base = 0.9
radius_m = 60_268_000
radians_per_second_to_degrees_per_day = (180 / math.pi) * 86_400

factor_2 = float(ledoux_factor(2))
factor_3 = float(ledoux_factor(3))
assert ledoux_factor(2) == Fraction(1, 2)
assert ledoux_factor(3) == Fraction(2, 3)

# These are the integrals of the normalized kernels over the shell.
weight_2 = 1 - shell_base**5
weight_3 = 1 - shell_base**7
weight_difference = weight_3 - weight_2
shell_excess = (rate_a - rate_b) / weight_2
shell_speed = shell_excess * shell_base * radius_m

# Subtracting the known nonrotating baselines leaves these rotational terms.
pattern_a_2 = factor_2 * rate_a
pattern_a_3 = factor_3 * rate_a
pattern_b_2 = factor_2 * (rate_b + weight_2 * shell_excess)
pattern_b_3 = factor_3 * (rate_b + weight_3 * shell_excess)
split_2 = (pattern_b_2 - pattern_a_2) * radians_per_second_to_degrees_per_day
split_3 = (pattern_b_3 - pattern_a_3) * radians_per_second_to_degrees_per_day
assert abs(split_2) < 1e-9
assert math.isclose(split_3, 0.235508, abs_tol=1e-6)


def fit_rotation(pattern_2, pattern_3):
    mean_2 = pattern_2 / factor_2
    mean_3 = pattern_3 / factor_3
    fitted_shell = (mean_3 - mean_2) / weight_difference
    fitted_deep = mean_2 - weight_2 * fitted_shell
    return fitted_deep, fitted_shell


fitted_deep, fitted_shell = fit_rotation(pattern_b_2, pattern_b_3)
assert math.isclose(fitted_deep, rate_b, rel_tol=1e-12)
assert math.isclose(fitted_shell, shell_excess, rel_tol=1e-12)

determinant = factor_2 * factor_3 * weight_difference
response_2 = weight_3 / (factor_2 * weight_difference)
response_3 = -weight_2 / (factor_3 * weight_difference)
mode_2_error = 0.05 / radians_per_second_to_degrees_per_day
biased_deep, _ = fit_rotation(pattern_a_2 + mode_2_error, pattern_a_3)
joint_rate_error = response_2 * mode_2_error
assert math.isclose(biased_deep - rate_a, joint_rate_error, rel_tol=1e-10)
fixed_shell_rate_error = mode_2_error / factor_2
joint_period_error = -period_a * joint_rate_error / rate_a
fixed_shell_period_error = -period_a * fixed_shell_rate_error / rate_a

print(f'Shell weights {weight_2:.7f}, {weight_3:.7f}')
print(f'Shell excess {shell_excess:.5e} rad/s, speed {shell_speed:.1f} m/s')
print(f'Pattern-speed differences {split_2:.2e}, {split_3:.6f} deg/day')
print(f'Sensitivity determinant {determinant:.7f}')
print(f'Deep-rate response coefficients {response_2:.5f}, {response_3:.5f}')
print(f'Joint-fit deep-rate error {joint_rate_error * radians_per_second_to_degrees_per_day:+.5f} deg/day')
print(f'First-order period errors {joint_period_error:+.2f} s jointly, {fixed_shell_period_error:+.2f} s with shell fixed')
