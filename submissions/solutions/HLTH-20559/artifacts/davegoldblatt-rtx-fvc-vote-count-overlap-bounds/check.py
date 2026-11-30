import math
from fractions import Fraction
n_studies = [4, 14, 20, 9, 6]
table_b_improve = [0, 4, 10, 4, 4]
table_c_improve = [1, 1, 2, 1, 1]
table_c_worsen_6m = 1
table_pct_12m = [10, 50]
text_headline = [1, 7, 11, 2, 5]
text_6m_parts = [3, 1, 1]
text_12m_parts = [9, 1, 1]
text_24m_baseline_only = 1
text_24m_both = 1
text_latest_parts = [4, 1]
rtx_studies_total = 34
dlco_12m_table_b = 7
dlco_12m_table_c = 2
dlco_12m_text_parts = [6, 1, 1]
dlco_12m_text_headline = 7

from fractions import Fraction
b = table_b_improve
c = table_c_improve
# order of timepoints: 3m, 6m, 12m, 24m, latest
lo = [max(x, y) for x, y in zip(b, c)]
hi = [x + y for x, y in zip(b, c)]
inside = [l <= t <= h for l, t, h in zip(lo, text_headline, hi)]
assert lo == [1, 4, 10, 4, 4]
assert hi == [1, 5, 12, 5, 5]
assert inside == [True, False, True, False, True]
# 12 months FVC: text parts = [baseline only, controls only, both]
overlap_12 = b[2] + c[2] - text_headline[2]
assert overlap_12 == 1 == text_12m_parts[2]
assert text_12m_parts[0] + text_12m_parts[2] == b[2]
assert text_12m_parts[1] + text_12m_parts[2] == c[2]
assert sum(text_12m_parts) == text_headline[2]
share_12 = Fraction(text_headline[2], n_studies[2])
assert share_12 * 100 == 55
assert sum(table_pct_12m) == 60
# 12 months DLCO: the same reading rebuilds the table; parts exceed the headline by 1
assert dlco_12m_text_parts[0] + dlco_12m_text_parts[2] == dlco_12m_table_b
assert dlco_12m_text_parts[1] + dlco_12m_text_parts[2] == dlco_12m_table_c
assert sum(dlco_12m_text_parts) - dlco_12m_text_headline == 1
# 6 months: text parts = [baseline only, controls only, both]
base6, ctrl6, both6 = text_6m_parts
parts_6 = base6 + ctrl6 + both6
assert parts_6 == 5
assert text_headline[1] - parts_6 == 2
assert text_headline[1] > hi[1] + table_c_worsen_6m
assert base6 + both6 == b[1]
# reading A: the controls-only study improved -> c would be 2, table prints 1
c6_reading_a = ctrl6 + both6
assert c6_reading_a == 2
assert c6_reading_a != c[1]
# reading B: the controls-only study is the one that worsened -> all three cells match
assert both6 == c[1]
assert ctrl6 == table_c_worsen_6m
improving_6_b = base6 + both6
assert improving_6_b == 4 == lo[1]
share_6_text = Fraction(text_headline[1], n_studies[1])
share_6_table = (Fraction(lo[1], n_studies[1]), Fraction(hi[1], n_studies[1]))
assert share_6_text == Fraction(1, 2)
assert share_6_table == (Fraction(2, 7), Fraction(5, 14))
# 24 months: text-derived b and c versus table
text_b_24 = text_24m_baseline_only + text_24m_both
text_c_24 = text_24m_both
assert text_c_24 == c[3]
assert b[3] == 2 * text_b_24
share_24_text = Fraction(text_headline[3], n_studies[3])
share_24_table = (Fraction(lo[3], n_studies[3]), Fraction(hi[3], n_studies[3]))
assert share_24_text == Fraction(2, 9)
assert share_24_table == (Fraction(4, 9), Fraction(5, 9))
assert share_24_table[0] == 2 * share_24_text
# latest follow-up: same count, two denominators
assert sum(text_latest_parts) == text_headline[4] == hi[4]
assert round(100 * text_headline[4] / rtx_studies_total, 1) == 14.7
assert round(100 * text_headline[4] / n_studies[4]) == 83
print('bounds', list(zip(lo, hi)), 'text', text_headline, 'inside', inside)
print('12m distinct share', float(share_12), '| 6m improving if controls-only study worsened', improving_6_b, '| 24m text', float(share_24_text), '24m table', [float(x) for x in share_24_table])
