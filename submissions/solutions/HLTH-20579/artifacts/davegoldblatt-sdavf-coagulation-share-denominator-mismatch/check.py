import math
from fractions import Fraction
analyzed = 115
described = 63
pct_single_level = 52.4
pct_temp_clip = 11.1
pct_vein_excision = 15.9
pct_coag_alone = 27.5
pct_epidural = 11.1

def fits(pct, n):
    t = round(pct*10)
    out = []
    for k in range(n + 1):
        if (10*t - 5)*n <= 10000*k < (10*t + 5)*n:
            out.append(k)
    return out
assert fits(pct_single_level, described) == [33]
assert fits(pct_temp_clip, described) == [7]
assert fits(pct_vein_excision, described) == [10]
assert fits(pct_epidural, described) == [7]
assert fits(pct_coag_alone, described) == []
assert fits(pct_coag_alone, analyzed) == []
assert round(100*17/described, 1) == 27.0 and round(100*18/described, 1) == 28.6
assert round(100*31/analyzed, 1) == 27.0 and round(100*32/analyzed, 1) == 27.8
pairs = []
for n in range(1, described + 1):
    for k in fits(pct_coag_alone, n):
        pairs.append((k, n))
assert pairs == [(11, 40), (14, 51)]
wider = []
for n in range(1, analyzed + 1):
    if fits(pct_coag_alone, n):
        wider.append(n)
assert wider == [40, 51, 69, 80, 91, 102, 109]
share_of_described = []
uncounted = []
for k, n in pairs:
    share_of_described.append(round(100*k/described, 1))
    uncounted.append(described - n)
assert share_of_described == [17.5, 22.2]
assert uncounted == [23, 12]
no_technique = analyzed - described
assert no_technique == 52 and round(100*no_technique/analyzed, 1) == 45.2
print(pairs, wider, share_of_described, uncounted)
