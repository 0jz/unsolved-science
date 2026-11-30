import math
from fractions import Fraction
table4_bw_kg = 7.9
table4_weeks = 16.2
bw_week_studies = [9.43, 8.5, 7, 11.8, 4.4, 8.4, 5.2, 13.7, 2.7]
weeks_week_studies = [12, 24, 12, 12, 8, 24, 8, 12, 3]
mohorko_loss_male = 18
mohorko_loss_female = 11
mohorko_n = 35
mohorko_female_pct = 71.4
mohorko_weeks = 12
valinejad_arms = [8.1, 5.7, 5.2]
valinejad_weeks = 6
sun_arms = [2.9, 2.9, 2.6]
sun_days = 28
pinsawas_arms = [4.1, 4]
pinsawas_weeks = 52
kikuchi_vlcd_bw = 8
kikuchi_lcd_bw = 5.4
kikuchi_weeks = 8
alaamri_bw = 13
alaamri_months = 6
sethi_months = 4
falkenhain2021_bw_12wk = 5.6
falkenhain2021_bw_24wk = 8.4

labels = ['Paoli', 'Falkenhain2022', 'Wu', 'Li', 'Perissiou', 'Falkenhain2021', 'GuevaraCruz', 'Michalczyk', 'Loung']
loss = dict(zip(labels, bw_week_studies))
weeks = dict(zip(labels, weeks_week_studies))
n_f = round(mohorko_n * mohorko_female_pct / 100)
n_m = mohorko_n - n_f
assert (n_f, n_m) == (25, 10)
wpm = 52 / 12
loss['Mohorko'] = (n_m * mohorko_loss_male + n_f * mohorko_loss_female) / mohorko_n
weeks['Mohorko'] = mohorko_weeks
loss['Valinejad'] = sum(valinejad_arms) / len(valinejad_arms)
weeks['Valinejad'] = valinejad_weeks
loss['Sun'] = sum(sun_arms) / len(sun_arms)
weeks['Sun'] = sun_days / 7
loss['Pinsawas'] = sum(pinsawas_arms) / len(pinsawas_arms)
weeks['Pinsawas'] = pinsawas_weeks
loss['Kikuchi'] = kikuchi_vlcd_bw
weeks['Kikuchi'] = kikuchi_weeks
loss['AlAamri'] = alaamri_bw
weeks['AlAamri'] = alaamri_months * wpm
assert len(loss) == 15 and abs(loss['Mohorko'] - 13.0) < 1e-9
total = sum(loss.values())
mean_loss = total / 15
assert abs(mean_loss - 7.888) < 0.001 and round(mean_loss, 1) == table4_bw_kg
alt_low = (total - loss['Kikuchi'] + (kikuchi_vlcd_bw + kikuchi_lcd_bw) / 2 - loss['Valinejad'] + valinejad_arms[2]) / 15
alt_high = (total - loss['Mohorko'] + (mohorko_loss_male + mohorko_loss_female) / 2) / 15
assert abs(alt_low - 7.725) < 0.001 and abs(alt_high - 7.988) < 0.001
assert round(alt_low, 1) == 7.7 and round(alt_high, 1) == 8.0
rate = {k: loss[k] / weeks[k] for k in loss}
mean_rate = sum(rate.values()) / len(rate)
ratio_of_table4_means = table4_bw_kg / table4_weeks
assert abs(mean_rate - 0.714) < 0.002 and abs(ratio_of_table4_means - 0.488) < 0.001
by_loss = sorted(loss, key=loss.get, reverse=True)
by_rate = sorted(rate, key=rate.get, reverse=True)
assert by_loss[0] == 'Michalczyk' and by_loss[-1] == 'Loung'
assert by_rate[0] == 'Michalczyk' and by_rate[-1] == 'Pinsawas' and by_rate[-2] == 'Falkenhain2021'
assert by_rate.index('Loung') == 5
assert by_loss.index('AlAamri') in (1, 2) and by_rate.index('AlAamri') == 11
assert by_loss.index('Pinsawas') == 12
spread = rate['Michalczyk'] / rate['Pinsawas']
assert 14 < spread < 15
spread_ex_52wk = rate['Michalczyk'] / rate['Falkenhain2021']
assert abs(spread_ex_52wk - 3.262) < 0.005
frac_by_week12 = falkenhain2021_bw_12wk / falkenhain2021_bw_24wk
assert abs(frac_by_week12 - 2 / 3) < 1e-6
mean_weeks_16 = (sum(weeks.values()) + sethi_months * wpm) / 16
assert abs(mean_weeks_16 - 15.02) < 0.01 and mean_weeks_16 < table4_weeks
print(round(mean_loss, 3), round(alt_low, 3), round(alt_high, 3), round(mean_rate, 3), round(ratio_of_table4_means, 3), round(spread, 2), round(spread_ex_52wk, 2), by_rate)
