import math


def dark_energy_factor(z, w0, wa):
    return (1 + z) ** (3 * (1 + w0 + wa)) * math.exp(-3 * wa * z / (1 + z))


def expansion_squared(z, omega_m, w0, wa):
    return omega_m * (1 + z) ** 3 + (1 - omega_m) * dark_energy_factor(z, w0, wa)


z1, z2, z3 = 0.51, 1.32, 2.33
reference = (0.300, -1.0, 0.0)
w0, wa = -0.75, -0.86

reference_first_squared = expansion_squared(z2, *reference) / expansion_squared(z1, *reference)
a1, a2 = (1 + z1) ** 3, (1 + z2) ** 3
f1 = dark_energy_factor(z1, w0, wa)
f2 = dark_energy_factor(z2, w0, wa)
denominator = (a2 - f2) - reference_first_squared * (a1 - f1)
assert denominator != 0.0
omega_m = (reference_first_squared * f1 - f2) / denominator
assert 0 < omega_m < 1
cpl = (omega_m, w0, wa)

cpl_first_squared = expansion_squared(z2, *cpl) / expansion_squared(z1, *cpl)
assert abs(cpl_first_squared - reference_first_squared) < 1e-12
assert abs(omega_m - 0.348522) < 5e-7
for matter_density, present_w, _ in (reference, cpl):
    q0 = 0.5 + 1.5 * present_w * (1 - matter_density)
    assert q0 < 0

reference_second_squared = expansion_squared(z3, *reference) / expansion_squared(z1, *reference)
cpl_second_squared = expansion_squared(z3, *cpl) / expansion_squared(z1, *cpl)
log_ratio_difference = 0.5 * math.log(cpl_second_squared / reference_second_squared)
fractional_difference = math.expm1(log_ratio_difference)
three_sigma_log_uncertainty = abs(log_ratio_difference) / 3
assert 0.00658 < fractional_difference < 0.00660
assert 0.00218 < three_sigma_log_uncertainty < 0.00220

print(f'Common first squared ratio = {reference_first_squared:.6f}')
print(f'CPL density factors = {f1:.7f}, {f2:.7f}')
print(f'Matched CPL matter fraction = {omega_m:.6f}')
print(f'Second squared ratios = {reference_second_squared:.5f}, {cpl_second_squared:.5f}')
print(f'Fractional separation = {fractional_difference:.3%}')
print(f'Three-sigma standard uncertainty in the log ratio = {three_sigma_log_uncertainty:.5f}')
