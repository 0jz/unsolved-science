import math
from fractions import Fraction
jeppesen_per_million_py = 64.6
buka_per_100k_py = 12.0
cetinkaya_per_100k_py = 11.05
grunau_per_100k_py = 23.2
harduar_morano_per_100k_py = 7.5
lee_per_100k_py = 42
wood_prevalence_pct = 1.6

import math
printed = [buka_per_100k_py, cetinkaya_per_100k_py, grunau_per_100k_py, harduar_morano_per_100k_py, lee_per_100k_py, jeppesen_per_million_py]
jeppesen_per_100k = jeppesen_per_million_py / 10
assert abs(jeppesen_per_100k - 6.46) < 1e-9
harmonized = printed[:-1] + [jeppesen_per_100k]
assert max(printed) == jeppesen_per_million_py and min(harmonized) == jeppesen_per_100k
assert sorted(harmonized, reverse=True)[:5] == [42, 23.2, 12.0, 11.05, 7.5]
spread = max(harmonized) / min(harmonized)
assert 6.4 < spread < 6.6
prev_per_100k = wood_prevalence_pct * 1000
assert abs(prev_per_100k - 1600) < 1e-6
ratio_lee = prev_per_100k / lee_per_100k_py
ratio_hm = prev_per_100k / harduar_morano_per_100k_py
assert 38.0 < ratio_lee < 38.2 and 213.2 < ratio_hm < 213.5
k = -math.log(1 - wood_prevalence_pct / 100)
t_lee = k / (lee_per_100k_py / 1e5)
t_hm = k / (harduar_morano_per_100k_py / 1e5)
assert 38.3 < t_lee < 38.5 and 215.0 < t_hm < 215.2
assert abs(t_hm / t_lee - 5.6) < 1e-9
print('Jeppesen per 100k', jeppesen_per_100k, '; six-row spread of printed rates', round(spread, 2))
print('prevalence per 100k', prev_per_100k, '; multiples of US annual rates', round(ratio_lee, 1), round(ratio_hm, 1))
print('constant-rate first-event horizons (years): Lee', round(t_lee, 1), 'Harduar-Morano', round(t_hm, 1), 'ratio', round(t_hm / t_lee, 1))
