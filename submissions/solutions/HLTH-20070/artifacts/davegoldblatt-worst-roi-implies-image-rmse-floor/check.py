import math
from fractions import Fraction
s1 = [6.37e-06, 3.99e-05, 0.000129, 0.000159, 0.000181]
s2 = [0.000111, 0.000695, 0.00139, 0.00171, 0.00124]
image_side = 512
roi_pixels = 625
n_test_cases = 100
hbb_max_pixel_error = 0.0074

import math
# team order: Robust-and-stable, YM&RH, DEEP_UL, deepx, HBB (s1 rank order)
n_pixels = image_side ** 2
factor = math.sqrt(roi_pixels / n_pixels)
assert abs(factor - 25 / 512) < 1e-12
floor_rmse = [v * factor for v in s2]
ratio = [f / a for f, a in zip(floor_rmse, s1)]
# coherence: s1 is a mean of 100 non-negative image RMSEs
assert all(f <= n_test_cases * a for f, a in zip(floor_rmse, s1))
assert [round(r, 3) for r in ratio] == [0.851, 0.851, 0.526, 0.525, 0.335]
roi_fraction = roi_pixels / n_pixels
assert round(100 * roi_fraction, 3) == 0.238
# illustrative witness: worst-ROI image assumed to have RMSE == s1
witness_share = [r * r for r in ratio]
assert [round(w, 2) for w in witness_share] == [0.72, 0.72, 0.28, 0.28, 0.11]
# rank comparison
order_s2 = sorted(range(5), key=lambda k: s2[k])
assert order_s2 == [0, 1, 4, 2, 3]
discordant = sum(1 for a in range(5) for b in range(a + 1, 5) if (s1[a] - s1[b]) * (s2[a] - s2[b]) < 0)
assert discordant == 2
# fifth-place worst ROI: max pixel error vs ROI RMSE
assert hbb_max_pixel_error / 25 <= s2[4] <= hbb_max_pixel_error
k_max = math.floor(roi_pixels * s2[4] ** 2 / hbb_max_pixel_error ** 2)
assert k_max == 17
print(floor_rmse, ratio, witness_share, order_s2, discordant, k_max)
