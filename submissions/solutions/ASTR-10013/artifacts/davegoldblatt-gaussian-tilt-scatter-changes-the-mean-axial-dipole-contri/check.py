import math


def mean_source(mu, sigma):
    return math.sin(mu) * math.exp(-sigma**2 / 2)


def second_moment(mu, sigma):
    return (1 - math.cos(2 * mu) * math.exp(-2 * sigma**2)) / 2


def gaussian_average(function, mu, sigma, n=20_000):
    step = 20 / n
    total = 0.0
    for i in range(n):
        z = -10 + (i + 0.5) * step
        total += function(mu + sigma * z) * math.exp(-z**2 / 2)
    return total * step / math.sqrt(math.tau)


mu = math.radians(6)
sigma_15 = math.radians(15)
sigma_30 = math.radians(30)
attenuation = math.exp(-sigma_30**2 / 2)
matched_mu = math.asin(math.sin(mu) / attenuation)

for angle, scatter in ((mu, sigma_15), (mu, sigma_30), (matched_mu, sigma_30)):
    assert abs(gaussian_average(math.sin, angle, scatter) - mean_source(angle, scatter)) < 1e-9
    numeric_second = gaussian_average(lambda x: math.sin(x)**2, angle, scatter)
    assert abs(numeric_second - second_moment(angle, scatter)) < 1e-9

reference_mean = mean_source(mu, 0.0)
matched_mean = mean_source(matched_mu, sigma_30)
assert abs(matched_mean - reference_mean) < 1e-12
loss = 1 - attenuation
shift_deg = math.degrees(mu - math.asin(mean_source(mu, sigma_30)))
ratio = mean_source(mu, sigma_30) / mean_source(mu, sigma_15)
regional_sd = math.sqrt(second_moment(matched_mu, sigma_30) - matched_mean**2)
relative_sd = regional_sd / (math.sqrt(1_000) * matched_mean)
assert abs(attenuation - 0.87190236) < 1e-8
assert abs(math.degrees(matched_mu) - 6.8855) < 1e-4
assert abs(shift_deg - 0.77089) < 1e-5
assert abs(ratio - 0.90230) < 1e-5
assert abs(regional_sd - 0.4565) < 1e-4
assert abs(relative_sd - 0.1381) < 1e-4
print(attenuation, loss, shift_deg, ratio)
print(math.degrees(matched_mu), matched_mean, regional_sd, relative_sd)
