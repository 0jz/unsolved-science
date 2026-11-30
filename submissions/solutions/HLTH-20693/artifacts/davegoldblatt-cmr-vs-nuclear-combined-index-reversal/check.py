import math
from fractions import Fraction
danad_cmr = [90, 94]
danad_spect = [70, 78]
sagris_cmr = [72, 77]
sagris_spect = [63, 78]
pacific2_cmr = [66, 62]
pacific2_spect = [67, 61]
dannicad_cmr = [41, 84]
dannicad_mps = [36, 94]
dannicad_randomised = 392
dannicad_completed = 292

from fractions import Fraction as F

rows = {'Danad': (danad_cmr, danad_spect), 'Sagris': (sagris_cmr, sagris_spect), 'PACIFIC 2': (pacific2_cmr, pacific2_spect), 'Dan-NICAD': (dannicad_cmr, dannicad_mps)}
dj = {}
tie = {}
for name in rows:
    cmr, nuc = rows[name]
    dse, dsp = cmr[0] - nuc[0], cmr[1] - nuc[1]
    dj[name] = F(dse + dsp, 100)
    tie[name] = F(-dsp, dse - dsp)
assert dj == {'Danad': F(36, 100), 'Sagris': F(8, 100), 'PACIFIC 2': F(0), 'Dan-NICAD': F(-5, 100)}
assert tie['Dan-NICAD'] == F(2, 3) and tie['Sagris'] == F(1, 10) and tie['PACIFIC 2'] == F(1, 2)
assert not (0 <= tie['Danad'] <= 1)

se_c, sp_c = dannicad_cmr
se_m, sp_m = dannicad_mps
lr_pos_cmr, lr_pos_mps = F(se_c, 100 - sp_c), F(se_m, 100 - sp_m)
lr_neg_cmr, lr_neg_mps = F(100 - se_c, sp_c), F(100 - se_m, sp_m)
assert lr_pos_mps == 6 and lr_pos_cmr == F(41, 16) and lr_pos_mps > 2 * lr_pos_cmr
assert lr_neg_mps < lr_neg_cmr

half = F(1, 2)
lr_neg_cmr_min = (100 - se_c - half) / (sp_c + half)
lr_neg_mps_max = (100 - se_m + half) / (sp_m - half)
assert lr_neg_mps_max < lr_neg_cmr_min
j_cmr_max = se_c + sp_c + 1 - 100
j_mps_min = se_m + sp_m - 1 - 100
assert j_cmr_max == 26 and j_mps_min == 29 and j_mps_min > j_cmr_max
gain, loss = se_c - se_m, sp_m - sp_c
tie_lo = F(loss - 1, (loss - 1) + (gain + 1))
tie_hi = F(loss + 1, (loss + 1) + (gain - 1))
assert tie_lo == F(3, 5) and tie_hi == F(11, 15)
not_completed = F(dannicad_randomised - dannicad_completed, dannicad_randomised)
assert not_completed == F(25, 98)
print({k: float(v) for k, v in dj.items()}, float(lr_pos_cmr), float(lr_pos_mps), round(float(lr_neg_cmr), 3), round(float(lr_neg_mps), 3), float(tie_lo), float(tie_hi), round(float(not_completed), 3))
