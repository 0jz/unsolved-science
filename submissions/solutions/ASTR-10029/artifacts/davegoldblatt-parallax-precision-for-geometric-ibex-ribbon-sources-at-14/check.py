import math

measured_parallax = 0.41
current_sigma = 0.15
systematic_floor = 0.030


def geometric_parallax(distance_au):
    return math.degrees(1 / distance_au)


def geometric_distance(parallax_deg):
    return 1 / math.radians(parallax_deg)


inverted_distances = (
    geometric_distance(measured_parallax),
    geometric_distance(measured_parallax + current_sigma),
    geometric_distance(measured_parallax - current_sigma),
)
benchmark_distances = (300, 1000, math.inf)
benchmark_parallaxes = tuple(geometric_parallax(d) for d in benchmark_distances)
residuals = tuple(abs(measured_parallax - p) / current_sigma for p in benchmark_parallaxes)
near_parallax = geometric_parallax(140)
parallax_difference = near_parallax - benchmark_parallaxes[0]
target_sigma = parallax_difference / 5
precision_factor = current_sigma / target_sigma
counting_only_exposure = precision_factor ** 2
current_stat_variance = current_sigma ** 2 - systematic_floor ** 2
target_stat_variance = target_sigma ** 2 - systematic_floor ** 2
exposure_with_floor = current_stat_variance / target_stat_variance

assert tuple(round(d, 2) for d in inverted_distances) == (139.75, 102.31, 220.37)
assert tuple(round(z, 2) for z in residuals) == (1.46, 2.35, 2.73)
assert round(target_sigma, 5) == 0.04365
assert round(math.sqrt(target_stat_variance), 5) == 0.03171
assert round(counting_only_exposure, 2) == 11.81
assert round(exposure_with_floor, 2) == 21.48

print('Inverted distances (au)', inverted_distances)
print('Fixed near and benchmark parallaxes (deg)', near_parallax, benchmark_parallaxes)
print('Residuals in standard deviations', residuals)
print('Target total standard deviation (deg)', target_sigma)
print('Precision improvement factor', precision_factor)
print('Target statistical standard deviation with floor (deg)', math.sqrt(target_stat_variance))
print('Exposure factors for counting noise alone and with a systematic floor', counting_only_exposure, exposure_with_floor)
