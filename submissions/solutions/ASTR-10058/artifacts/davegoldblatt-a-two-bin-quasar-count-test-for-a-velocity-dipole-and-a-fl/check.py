from math import cos, exp, log, pi, sin, sqrt

beta = 370.0 / 299792.458
speed_factor = 2.07
alpha = 1.26
sample_size = 1_360_000
faint_slope, split_slope = 1.75, 2.0
log_width = log(2) / ((faint_slope + split_slope) / 2)
bright_count = sample_size * exp(-(
    faint_slope * log_width + (split_slope - faint_slope) * log_width / 2
))
faint_count = sample_size - bright_count
low_slope = (faint_slope * sample_size - split_slope * bright_count) / faint_count
high_slope = split_slope

def kinematic_dipole(speed, effective_slope):
    return speed * (2 + (1 + alpha) * effective_slope)

fast_beta = speed_factor * beta
fast_low = kinematic_dipole(fast_beta, low_slope)
cmb_low = kinematic_dipole(beta, low_slope)
intrinsic = fast_low - cmb_low
fast_high = kinematic_dipole(fast_beta, high_slope)
intrinsic_high = kinematic_dipole(beta, high_slope) + intrinsic
contrast_gap = (fast_high - fast_low) - (intrinsic_high - (cmb_low + intrinsic))

steps = 4000
step = pi / steps
angles = ((i + 0.5) * step for i in range(steps))
second_moment = sum(cos(angle)**2 * sin(angle) for angle in angles) * step / 2
component_variance = 9 * second_moment
noise = sqrt(component_variance * (1 / faint_count + 1 / bright_count))
required_count = 4 * component_variance * (3 / contrast_gap)**2

assert abs(faint_count - bright_count) < 1e-8
assert abs(low_slope - 1.5) < 1e-12
assert abs(cmb_low + intrinsic - fast_low) < 1e-15
assert abs(contrast_gap - (fast_beta - beta) * (1 + alpha) * (high_slope - low_slope)) < 1e-15
assert abs(second_moment - 1 / 3) < 1e-6
assert abs(contrast_gap - 0.00149226) < 1e-8
assert abs(noise - 0.00297044) < 1e-8
assert abs(contrast_gap / noise - 0.50237) < 1e-5
assert abs(required_count / 1e6 - 48.50) < 0.01
print(low_slope, high_slope, fast_low, fast_high, intrinsic_high)
print(contrast_gap, noise, contrast_gap / noise, required_count)
