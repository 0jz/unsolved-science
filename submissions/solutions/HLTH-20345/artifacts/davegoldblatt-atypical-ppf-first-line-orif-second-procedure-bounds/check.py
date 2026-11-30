import math
from fractions import Fraction
n_cases_stated_in_text = 25
n_articles_stated_in_text = 13
n_table_rows = 23
n_author_labels = 16
n_distinct_reference_numbers = 15
n_conservative_first = 9
n_stem_revision_first = 1
n_conservative_first_then_orif = 4
n_conservative_first_then_orif_with_later_procedure = 0
orif_first_followup_months = [30, 7, 8, 4, 24, 12, 6, 4, 3, 6, 6, 12, 12]
orif_first_second_procedure = [1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1]
orif_first_healed = [1, 0, 0, 0, 1, 1, 0, 1, 0, 1, 1, 1, 1]
orif_first_later_stem_revision = [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1]

from fractions import Fraction as F
n = len(orif_first_followup_months)
assert n == len(orif_first_second_procedure) == len(orif_first_healed) == len(orif_first_later_stem_revision) == 13
assert n + n_conservative_first + n_stem_revision_first == n_table_rows == 23
reop = sum(orif_first_second_procedure)
stem = sum(orif_first_later_stem_revision)
assert all(s == 1 for s, r in zip(orif_first_second_procedure, orif_first_later_stem_revision) if r == 1)
rows = list(zip(orif_first_followup_months, orif_first_second_procedure, orif_first_healed))
reop_months = sorted(m for m, s, h in rows if s == 1)
reop_healed = sum(1 for m, s, h in rows if s == 1 and h == 1)
single_healed = sorted(m for m, s, h in rows if s == 0 and h == 1)
single_open = sorted(m for m, s, h in rows if s == 0 and h == 0)
assert reop == 5 and stem == 2 and reop_healed == 4
assert reop_months == [6, 6, 12, 12, 30]
assert single_healed == [4, 6, 12, 24] and single_open == [3, 4, 7, 8]
assert reop + len(single_healed) + len(single_open) == n
assert min(orif_first_followup_months) == 3 and max(orif_first_followup_months) == 30
# healed and unhealed single-procedure rows overlap in follow-up, so status is not separated by follow-up length
assert min(single_healed) <= max(single_open)
def pct(a, b):
    return round(float(F(a, b)) * 100, 1)
assert pct(reop, n) == 38.5 and pct(stem, n) == 15.4
assert pct(len(single_healed), n) == 30.8 and pct(len(single_open), n) == 30.8
# sensitivity: count rows where ORIF was the first operation after conservative care
assert n_conservative_first_then_orif <= n_conservative_first
n_wide = n + n_conservative_first_then_orif
reop_wide = reop + n_conservative_first_then_orif_with_later_procedure
assert F(reop_wide, n_wide) == F(5, 17) and pct(reop_wide, n_wide) == 29.4
assert n_cases_stated_in_text - n_table_rows == 2
assert n_author_labels - n_articles_stated_in_text == 3 and n_distinct_reference_numbers - n_articles_stated_in_text == 2
print('ORIF-first rows', n, '; later procedure recorded', reop, 'at months', reop_months, '; later stem revision', stem)
print('single procedure healed at months', single_healed, '; single procedure under observation at months', single_open)
print('share with later procedure recorded: ORIF-first', pct(reop, n), '; first-operation ORIF', pct(reop_wide, n_wide))
print('rows vs stated cases', n_table_rows, n_cases_stated_in_text, '; author labels / reference numbers vs stated articles', n_author_labels, n_distinct_reference_numbers, n_articles_stated_in_text)
