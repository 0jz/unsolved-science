from math import log

published_radius = 70.33
loose_deficit, tight_deficit = 0.030, 0.015

def crossing(r0, gamma, deficit):
    return r0 * (3 * (gamma - deficit) / ((3 - gamma) * deficit))**(1 / gamma)

def log_counts(radius, r0, gamma, steps=20000):
    fractions = ((i + 0.5) / steps for i in range(steps))
    mean_correlation = 3 / steps * sum(
        (r0 / (radius * fraction))**gamma * fraction**2
        for fraction in fractions
    )
    return log(radius**3 * (1 + mean_correlation))

def dimension(radius, r0, gamma, step=1e-4):
    upper = log_counts(radius * (1 + step), r0, gamma)
    lower = log_counts(radius * (1 - step), r0, gamma)
    return (upper - lower) / (log(1 + step) - log(1 - step))

r0_values, tight_radii, ratios = [], [], []
for gamma in (1.8, 1.6):
    r0 = published_radius / crossing(1, gamma, loose_deficit)
    tight_radius = crossing(r0, gamma, tight_deficit)
    ratio = tight_radius / published_radius
    assert abs(dimension(published_radius, r0, gamma) - 2.970) < 2e-4
    assert abs(dimension(tight_radius, r0, gamma) - 2.985) < 2e-4
    biased_r0 = r0 * 2**(2 / gamma)
    biased_ratio = crossing(biased_r0, gamma, tight_deficit) / crossing(biased_r0, gamma, loose_deficit)
    assert abs(biased_ratio - ratio) < 1e-12
    r0_values.append(r0)
    tight_radii.append(tight_radius)
    ratios.append(ratio)

sensitivity = -1 / (1.8 - loose_deficit)
difference = tight_radii[1] - tight_radii[0]
relative_separation = ratios[1] / ratios[0] - 1
residual_error_target = difference / 3
assert abs(r0_values[0] - 4.3879) < 1e-4
assert abs(r0_values[1] - 3.6816) < 1e-4
assert abs(tight_radii[0] - 103.85) < 0.01
assert abs(tight_radii[1] - 109.11) < 0.01
assert abs(ratios[0] - 1.4766) < 1e-4
assert abs(ratios[1] - 1.5514) < 1e-4
assert abs(sensitivity + 0.565) < 1e-4
assert abs(relative_separation - 0.0506) < 1e-4
assert abs(difference - 5.26) < 0.01
assert abs(residual_error_target - 1.75) < 0.01
print(r0_values, tight_radii, ratios, sensitivity)
print(difference, relative_separation, residual_error_target)
