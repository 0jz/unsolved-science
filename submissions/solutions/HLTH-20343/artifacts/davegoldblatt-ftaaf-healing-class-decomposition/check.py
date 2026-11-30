import math
from fractions import Fraction
n_total = 139
healed_total = 84
nonhealed_total = 55
n_by_height = [50, 67, 22]
fistulotomy_healed = [26, 10]
fistulotomy_nonhealed = [3, 2]
ss_surgical_healed = [8, 13, 8]
ss_surgical_nonhealed = [5, 17, 5]
mini_healed = [2, 11, 2]
mini_nonhealed = [2, 10, 2]
table5_nonhealed_by_class = [5, 27, 14]
n_fistulotomy = 41
n_lift = 31
n_flap = 13
n_fist_repair = 12
n_prp = 14
n_fibrin = 8
n_filac = 5
n_stem_cells = 1
n_plug = 1
n_drain_seton = 8
n_cutting_seton = 5
pct_ss_class_abstract = 51.8
pct_fist_repair_healed = 91.7
pct_rest_vs_fist_repair = 57.5
pct_cutting_seton_healed = 20.0
pct_rest_vs_cutting_seton = 61.9
z_95 = 1.96

from fractions import Fraction as F
import math
assert n_total - healed_total == nonhealed_total and sum(n_by_height) == n_total
fist_h = sum(fistulotomy_healed); fist_n = fist_h + sum(fistulotomy_nonhealed)
ss_h = sum(ss_surgical_healed); ss_n = ss_h + sum(ss_surgical_nonhealed)
mini_h = sum(mini_healed); mini_n = mini_h + sum(mini_nonhealed)
assert (fist_h, fist_n) == (36, 41) and fist_n == n_fistulotomy
assert (ss_h, ss_n) == (29, 56) and ss_n == n_lift + n_flap + n_fist_repair
assert (mini_h, mini_n) == (15, 29) and mini_n == n_prp + n_fibrin + n_filac + n_stem_cells + n_plug
assert [fist_n - fist_h, ss_n - ss_h, mini_n - mini_h] == table5_nonhealed_by_class
assert round(100 * ss_h / ss_n, 1) == pct_ss_class_abstract
t4_h = fist_h + ss_h + mini_h; t4_n = fist_n + ss_n + mini_n
seton_n = n_total - t4_n; seton_h = healed_total - t4_h
assert (t4_h, t4_n) == (80, 126)
assert seton_n == n_drain_seton + n_cutting_seton == 13 and seton_h == 4
fh = fistulotomy_healed + [0]; fn = fistulotomy_nonhealed + [0]
t4_height = [fh[k] + fn[k] + ss_surgical_healed[k] + ss_surgical_nonhealed[k] + mini_healed[k] + mini_nonhealed[k] for k in range(3)]
omitted_height = [a - b for a, b in zip(n_by_height, t4_height)]
assert t4_height == [46, 63, 17] and omitted_height == [4, 4, 5] and sum(omitted_height) == seton_n
fr = [k for k in range(n_fist_repair + 1) if round(100 * k / n_fist_repair, 1) == pct_fist_repair_healed]
cs = [k for k in range(n_cutting_seton + 1) if round(100 * k / n_cutting_seton, 1) == pct_cutting_seton_healed]
assert fr == [11] and cs == [1]
assert round(100 * (healed_total - fr[0]) / (n_total - n_fist_repair), 1) == pct_rest_vs_fist_repair
assert round(100 * (healed_total - cs[0]) / (n_total - n_cutting_seton), 1) == pct_rest_vs_cutting_seton
lift_flap_h = ss_h - fr[0]; lift_flap_n = n_lift + n_flap
lift_flap = F(lift_flap_h, lift_flap_n)
drain = F(seton_h - cs[0], n_drain_seton)
mini = F(mini_h, mini_n)
assert (lift_flap_h, lift_flap_n) == (18, 44) and lift_flap == F(9, 22)
assert drain == F(3, 8) and F(seton_h, seton_n) == F(4, 13)
gap_class = float(F(ss_h, ss_n) - mini) * 100
gap_split = float(mini - lift_flap) * 100
assert 0 < gap_class < 0.1 and 10.7 < gap_split < 10.9
p_m = mini_h / mini_n; p_l = lift_flap_h / lift_flap_n
se = math.sqrt(p_m * (1 - p_m) / mini_n + p_l * (1 - p_l) / lift_flap_n)
ci_lo = 100 * (p_m - p_l - z_95 * se); ci_hi = 100 * (p_m - p_l + z_95 * se)
assert -12.6 < ci_lo < -12.3 and 34.0 < ci_hi < 34.2
lift_lo = max(0, lift_flap_h - n_flap); lift_hi = min(n_lift, lift_flap_h)
assert (lift_lo, lift_hi) == (5, 18)
assert round(100 * t4_h / t4_n, 1) == 63.5 and round(100 * healed_total / n_total, 1) == 60.4
print('LIFT+flap healed', lift_flap_h, '/', lift_flap_n, round(float(lift_flap) * 100, 1))
print('drain seton healed 3/8', float(drain) * 100, '; all omitted 4/13', round(400 / 13, 1), '; omitted by height', omitted_height)
print('mini-invasive minus LIFT+flap, points', round(gap_split, 1), 'approx 95% interval', round(ci_lo, 1), round(ci_hi, 1), '; class minus mini', round(gap_class, 2))
print('LIFT alone bounds', lift_lo, lift_hi, 'of', n_lift)
