import math
from fractions import Fraction
n_group = 38
none_conventional = 27
ht = 8
hl = 3
dm = 2
multiple = 9

assert [round(100 * x / n_group) for x in (none_conventional, ht, hl, dm, multiple)] == [71, 21, 8, 5, 24]
with_any = n_group - none_conventional
mentions = ht + hl + dm
assert with_any == 11 and mentions == 13 and mentions - with_any == 2
sols = []
for a in range(hl + 1):
    for b in range(dm + 1):
        for c in range(dm + 1):
            for t in range(dm + 1):
                h = ht - a - b - t
                l = hl - a - c - t
                d = dm - b - c - t
                if min(h, l, d) >= 0 and h + l + d + a + b + c + t == with_any:
                    sols.append((h, l, d, a, b, c, t))
assert len(sols) == 7
assert {(s[3] + s[4] + s[5], s[6]) for s in sols} == {(2, 0), (0, 1)}
single = sorted({s[0] + s[1] + s[2] for s in sols})
assert single == [9, 10]
ht_only = sorted({s[0] for s in sols})
assert ht_only == [6, 7, 8]
max_multi_conventional = max(s[3] + s[4] + s[5] + s[6] for s in sols)
assert max_multi_conventional == 2
min_multi_with_nonconventional = multiple - max_multi_conventional
assert min_multi_with_nonconventional == 7
assert round(100 * ht_only[0] / n_group, 1) == 15.8 and round(100 * ht_only[-1] / n_group, 1) == 21.1
print(with_any, mentions, len(sols), single, ht_only, min_multi_with_nonconventional)
