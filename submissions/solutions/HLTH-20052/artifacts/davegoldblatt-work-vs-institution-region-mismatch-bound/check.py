import math
from fractions import Fraction
work_r3 = [104, 58, 44, 42, 35, 32, 21]
inst_r3 = [74, 134, 37, 21, 27, 25, 18]
work_r1 = [146, 74, 59, 75, 48, 40, 28]
inst_r1 = [104, 177, 52, 40, 38, 37, 22]
n_r3 = 336
n_r1 = 470
reported_nonresident_hic_ssa = 30
reported_nonresident_hic_seao = 21

from fractions import Fraction
# region order: SSA, HIC, SouthAsia, SEAO, LAC, NAME, CEECA
assert sum(work_r3) == n_r3 == sum(inst_r3)
assert sum(work_r1) == n_r1 == sum(inst_r1)
gap3 = [max(0, w - i) for w, i in zip(work_r3, inst_r3)]
gap1 = [max(0, w - i) for w, i in zip(work_r1, inst_r1)]
min_mismatch3 = sum(gap3)
min_mismatch1 = sum(gap1)
max_agree3 = sum(min(w, i) for w, i in zip(work_r3, inst_r3))
assert gap3 == [30, 0, 7, 21, 8, 7, 3]
assert min_mismatch3 == 76 == inst_r3[1] - work_r3[1]
assert max_agree3 == 260 and max_agree3 + min_mismatch3 == n_r3
assert gap1 == [42, 0, 7, 35, 10, 3, 6]
assert min_mismatch1 == 103 == inst_r1[1] - work_r1[1]
assert gap3[0] == reported_nonresident_hic_ssa
assert gap3[3] == reported_nonresident_hic_seao
share3 = Fraction(min_mismatch3, n_r3)
share1 = Fraction(min_mismatch1, n_r1)
hic_inst_working_elsewhere = Fraction(min_mismatch3, inst_r3[1])
tested_share = Fraction(gap3[0] + gap3[3], min_mismatch3)
untested_min = min_mismatch3 - gap3[0] - gap3[3]
assert round(float(share3), 3) == 0.226
assert round(float(share1), 3) == 0.219
assert round(float(hic_inst_working_elsewhere), 3) == 0.567
assert round(float(tested_share), 3) == 0.671
assert untested_min == 25
print(min_mismatch3, float(share3), min_mismatch1, float(share1), float(hic_inst_working_elsewhere), untested_min)
