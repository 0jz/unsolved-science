import math
from fractions import Fraction
n_assays = 9
lists_98_574 = [1, 1, 1, 1, 0, 1, 0, 1, 0]
lists_80_505 = [1, 0, 1, 0, 1, 0, 1, 0, 1]
lists_88_624 = [0, 0, 0, 0, 0, 0, 1, 0, 1]
isoform_stated = [0, 0, 1, 1, 1, 0, 0, 1, 0]
numeric_20kd_upper_bounds_pct = [4, 2, 5]

from fractions import Fraction
n = n_assays
# row order: Siemens, DiaSorin, Beckman-Coulter, IDS, Perkin-Elmer, BioSource, Adaltis, CisBio, DSL
assert all(len(v) == n for v in (lists_98_574, lists_80_505, lists_88_624, isoform_stated))
sole_98 = [int(a == 1 and b == 0 and c == 0) for a, b, c in zip(lists_98_574, lists_80_505, lists_88_624)]
other_cal = [int(b == 1 or c == 1) for b, c in zip(lists_80_505, lists_88_624)]
both = [s * i for s, i in zip(sole_98, isoform_stated)]
neither = [(1 - s) * (1 - i) for s, i in zip(sole_98, isoform_stated)]
assert sum(lists_98_574) == 6
assert sum(sole_98) == 4
assert sum(other_cal) == 5 and sum(lists_80_505) == 5 and sum(lists_88_624) == 2
assert all(s + o == 1 for s, o in zip(sole_98, other_cal))
assert sum(isoform_stated) == 4
assert sum(both) == 2 and [i for i in range(n) if both[i]] == [3, 7]
assert sum(neither) == 3 and [i for i in range(n) if neither[i]] == [0, 6, 8]
iso_among_sole = Fraction(sum(both), sum(sole_98))
iso_among_other = Fraction(sum(isoform_stated) - sum(both), sum(other_cal))
assert iso_among_sole == Fraction(1, 2) and iso_among_other == Fraction(2, 5)
not_stated = n - sum(isoform_stated)
assert not_stated == 5
# 'most' is a bare majority: one reclassified row removes it
assert 2 * not_stated > n and 2 * (not_stated - 1) < n
assert len(numeric_20kd_upper_bounds_pct) == 3 and max(numeric_20kd_upper_bounds_pct) == 5
print(sum(sole_98), sum(isoform_stated), sum(both), sum(neither), float(Fraction(sum(both), n)))
