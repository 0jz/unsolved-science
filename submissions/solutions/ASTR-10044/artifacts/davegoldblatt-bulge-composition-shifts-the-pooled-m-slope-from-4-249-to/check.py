import math


def fit(rows):
    total_weight = sum(weight for x, y, weight in rows)
    mean_x = sum(weight * x for x, y, weight in rows) / total_weight
    mean_y = sum(weight * y for x, y, weight in rows) / total_weight
    cross_product = sum(
        weight * (x - mean_x) * (y - mean_y) for x, y, weight in rows
    )
    x_sum_squares = sum(weight * (x - mean_x) ** 2 for x, y, weight in rows)
    slope = cross_product / x_sum_squares
    intercept = mean_y - slope * mean_x
    residual_sum_squares = sum(
        weight * (y - intercept - slope * x) ** 2 for x, y, weight in rows
    )
    return slope, intercept, math.sqrt(residual_sum_squares / total_weight)


dispersions = (70, 90, 110, 150, 200, 250, 300)
class_sorted = []
matched = []
for dispersion in dispersions:
    x = math.log10(dispersion / 200)
    pseudo_mass = 7.50 + 4.50 * x
    early_mass = 8.28 + 4.06 * x
    assigned_mass = pseudo_mass if dispersion <= 110 else early_mass
    class_sorted.append((x, assigned_mass, 1.0))
    matched.extend(((x, pseudo_mass, 3 / 7), (x, early_mass, 4 / 7)))

sorted_slope, sorted_intercept, sorted_rms = fit(class_sorted)
matched_slope, matched_intercept, matched_rms = fit(matched)
slope_shift = sorted_slope - matched_slope
offset_70 = 0.78 - 0.44 * math.log10(70 / 200)
offset_200 = 8.28 - 7.50

assert math.isclose(sorted_slope, 5.9748, abs_tol=0.0001)
assert math.isclose(sorted_intercept, 8.1290, abs_tol=0.0001)
assert math.isclose(sorted_rms, 0.2026, abs_tol=0.0001)
assert math.isclose(matched_slope, (3 * 4.50 + 4 * 4.06) / 7, abs_tol=1e-12)
assert math.isclose(matched_intercept, (3 * 7.50 + 4 * 8.28) / 7, abs_tol=1e-12)
assert math.isclose(matched_rms, 0.4171, abs_tol=0.0001)
assert math.isclose(slope_shift, 1.7263, abs_tol=0.0001)
assert math.isclose(offset_70, 0.9806, abs_tol=0.0001)
assert math.isclose(offset_200, 0.7800, abs_tol=1e-12)

print(f'Class-sorted sample slope {sorted_slope:.3f}, intercept {sorted_intercept:.3f}, RMS {sorted_rms:.3f} dex')
print(f'Matched control slope {matched_slope:.3f}, intercept {matched_intercept:.3f}, RMS {matched_rms:.3f} dex')
print(f'Slope shift {slope_shift:.3f}')
print(f'Class offsets at 70 and 200 km/s are {offset_70:.3f} and {offset_200:.3f} dex')
