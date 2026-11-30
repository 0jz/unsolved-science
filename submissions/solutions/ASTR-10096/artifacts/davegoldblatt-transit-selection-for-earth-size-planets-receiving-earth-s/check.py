from fractions import Fraction
import math

radius_exponent = Fraction(4, 5)
luminosity_exponent = Fraction(4)
distance_exponent = luminosity_exponent / 2
probability_exponent = radius_exponent - distance_exponent
period_exponent = Fraction(3, 2) * distance_exponent - Fraction(1, 2)
duration_exponent = period_exponent + probability_exponent
depth_exponent = -2 * radius_exponent
snr_exponent = depth_exponent + (duration_exponent - period_exponent) / 2

mass_ratio = 0.5
reference_period_days = 365.25
probability_ratio = mass_ratio ** float(probability_exponent)
period_ratio = mass_ratio ** float(period_exponent)
period_days = reference_period_days * period_ratio
transit_count_ratio = 1 / period_ratio
snr_ratio = mass_ratio ** float(snr_exponent)

print(f'Exponents for distance, probability, period, duration, depth and SNR: '
      f'{distance_exponent}, {probability_exponent}, {period_exponent}, '
      f'{duration_exponent}, {depth_exponent}, {snr_exponent}')
print(f'Probability ratio {probability_ratio:.3f}, period {period_days:.1f} days, '
      f'transit count ratio {transit_count_ratio:.3f}, SNR ratio {snr_ratio:.3f}')

assert (distance_exponent, probability_exponent, period_exponent,
        duration_exponent, depth_exponent, snr_exponent) == (
    2, Fraction(-6, 5), Fraction(5, 2), Fraction(13, 10),
    Fraction(-8, 5), Fraction(-11, 5),
)
assert math.isclose(probability_ratio, 2.297, abs_tol=0.0005)
assert math.isclose(period_days, 64.6, abs_tol=0.05)
assert math.isclose(transit_count_ratio, 5.657, abs_tol=0.0005)
assert math.isclose(snr_ratio, 4.595, abs_tol=0.0005)
