import math

log_stellar_mass = 10.5
low_log_mean = log_stellar_mass + math.log10(0.00025)
target_log_mean = log_stellar_mass + math.log10(0.003)
reference_scatter = 0.5
common_cut = 7.0


def normal_tail(z):
    return 0.5 * math.erfc(z / math.sqrt(2))


def selected_stats(mean, scatter, cut):
    a = (cut - mean) / scatter
    passing_fraction = normal_tail(a)
    density = math.exp(-0.5 * a**2) / math.sqrt(2 * math.pi)
    inverse_mills = density / passing_fraction
    selected_mean = mean + scatter * inverse_mills
    variance = scatter**2 * (1 + a * inverse_mills - inverse_mills**2)
    return selected_mean, math.sqrt(variance), passing_fraction


def solve_increasing(function, target, lower, upper):
    if not function(lower) <= target <= function(upper):
        raise ValueError('Target is outside the bracket')
    for _ in range(80):
        midpoint = (lower + upper) / 2
        if function(midpoint) < target:
            lower = midpoint
        else:
            upper = midpoint
    return (lower + upper) / 2


def geometric_ratio_percent(log_mean):
    return 100 * 10**(log_mean - log_stellar_mass)


tuned_cut = solve_increasing(
    lambda cut: selected_stats(low_log_mean, reference_scatter, cut)[0],
    target_log_mean, 6.0, 10.0,
)
tuned_mean, tuned_sd, tuned_pass = selected_stats(
    low_log_mean, reference_scatter, tuned_cut,
)
a = (tuned_cut - low_log_mean) / reference_scatter
log_scale = math.log(10) * reference_scatter
arithmetic_ratio = (
    geometric_ratio_percent(low_log_mean) * math.exp(0.5 * log_scale**2)
    * normal_tail(a - log_scale) / tuned_pass
)
reference_mean, _, _ = selected_stats(low_log_mean, reference_scatter, common_cut)

low_scatter = solve_increasing(
    lambda scatter: selected_stats(low_log_mean, scatter, common_cut)[0],
    target_log_mean, 0.05, 3.0,
)
high_log_mean = solve_increasing(
    lambda mean: selected_stats(mean, reference_scatter, common_cut)[0],
    target_log_mean, 7.0, 8.5,
)
low_selected_mean, low_sd, low_pass = selected_stats(
    low_log_mean, low_scatter, common_cut,
)
high_selected_mean, high_sd, high_pass = selected_stats(
    high_log_mean, reference_scatter, common_cut,
)

print(f'Tuned log mass cut {tuned_cut:.3f}, selected SD {tuned_sd:.3f} dex, '
      f'retained {100 * tuned_pass:.2f}%')
print(f'Tuned-cut geometric ratio {geometric_ratio_percent(tuned_mean):.4f}%, '
      f'arithmetic ratio {arithmetic_ratio:.4f}%')
print(f'Common-cut geometric ratio at 0.5 dex '
      f'{geometric_ratio_percent(reference_mean):.4f}% for the low normalization')
print(f'Common cut, low normalization: intrinsic SD {low_scatter:.3f} dex, '
      f'selected SD {low_sd:.3f} dex, retained {100 * low_pass:.1f}%')
print(f'Common cut, high normalization: intrinsic geometric ratio '
      f'{geometric_ratio_percent(high_log_mean):.4f}%, '
      f'selected SD {high_sd:.3f} dex, retained {100 * high_pass:.1f}%')

for fitted_mean in (tuned_mean, low_selected_mean, high_selected_mean):
    assert abs(fitted_mean - target_log_mean) < 1e-10
assert 0.180 < tuned_sd < 0.181
assert 0.334 < arithmetic_ratio < 0.335
assert 0.464 < high_sd < 0.466 and 0.746 < low_sd < 0.749
