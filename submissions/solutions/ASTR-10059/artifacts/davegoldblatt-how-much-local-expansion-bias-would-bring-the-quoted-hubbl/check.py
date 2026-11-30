from math import sqrt

local_h0, local_error = 73.2, 1.3
cmb_h0, cmb_error = 67.4, 0.5
halo_scatter, void_bias = 0.008, 0.05
omega_m = 0.315

gap = local_h0 - cmb_h0
baseline = gap / sqrt(local_error**2 + cmb_error**2)
halo = gap / sqrt(local_error**2 + cmb_error**2 + (halo_scatter * cmb_h0)**2)

def conditional_residual(bias):
    scale = 1 + bias
    return (local_h0 - scale * cmb_h0) / sqrt(local_error**2 + (scale * cmb_error)**2)

void = conditional_residual(void_bias)
full_bias = gap / cmb_h0
low, high = 0.0, full_bias
for _ in range(50):
    mid = (low + high) / 2
    if conditional_residual(mid) > 2:
        low = mid
    else:
        high = mid
two_sigma_bias = (low + high) / 2

def growth_integrand(a):
    return (omega_m / a + (1 - omega_m) * a**2)**(-1.5)

steps = 2000
integral = (growth_integrand(1) + sum(
    (4 if i % 2 else 2) * growth_integrand(i / steps)
    for i in range(1, steps)
)) / (3 * steps)
growth_rate = 1 / integral - 1.5 * omega_m
void_delta = -3 * void_bias / growth_rate
full_delta = -3 * full_bias / growth_rate
scatter_ratio = full_bias / halo_scatter

assert abs(baseline - 4.16416) < 1e-5
assert abs(halo - 3.88333) < 1e-5
assert abs(void - 1.73323) < 1e-5
assert abs(two_sigma_bias - 0.04448) < 1e-5
assert abs(full_bias - 0.0860534) < 1e-7
assert abs(scatter_ratio - 10.7567) < 1e-4
assert abs(growth_rate - 0.527) < 0.001
assert abs(void_delta + 0.285) < 0.001
assert abs(full_delta + 0.490) < 0.002
print(baseline, halo, void, two_sigma_bias, full_bias, scatter_ratio)
print(growth_rate, void_delta, full_delta)
