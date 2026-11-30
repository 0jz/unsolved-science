import math
from fractions import Fraction
articles_identified = 2293
abstracts_2095 = 2095
fulltext_included = 33
exclusion_reason_counts = [18, 4, 137, 8, 5, 6, 60]

total_excl = sum(exclusion_reason_counts)
assert total_excl == 238
ft_assessed = total_excl + fulltext_included
assert ft_assessed == 271
incl_rate = fulltext_included / ft_assessed
assert abs(incl_rate - 0.122) < 0.001
osa = exclusion_reason_counts[2]
other = exclusion_reason_counts[6]
assert (osa, other) == (137, 60)
osa_share_excl = osa / total_excl
osa_share_ft = osa / ft_assessed
other_share_excl = other / total_excl
assert abs(osa_share_excl - 0.576) < 0.001
assert abs(osa_share_ft - 0.506) < 0.001
assert abs(other_share_excl - 0.252) < 0.001
removed_if_screened = articles_identified - abstracts_2095
abs_excl_if_screened = abstracts_2095 - ft_assessed
assert (removed_if_screened, abs_excl_if_screened) == (198, 1824)
assert removed_if_screened + abs_excl_if_screened + total_excl + fulltext_included == articles_identified
ft_if_excluded = articles_identified - abstracts_2095
excl_if_excluded = ft_if_excluded - fulltext_included
gap_if_excluded = total_excl - excl_if_excluded
assert (ft_if_excluded, excl_if_excluded, gap_if_excluded) == (198, 165, 73)
print(total_excl, ft_assessed, round(incl_rate, 3), round(osa_share_excl, 3), round(osa_share_ft, 3), round(other_share_excl, 3), abs_excl_if_screened, gap_if_excluded)
