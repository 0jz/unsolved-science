import math
from fractions import Fraction
acute_articles = 17
aea_increase_articles_text = 14
aea_nochange_samples = 4
aea_nochange_pct = 15
aea_decrease_samples = 1
aea_decrease_pct = 4
twoag_articles_text = 14
twoag_increase_articles_text = 5
twoag_nochange_articles_text = 8
twoag_increase_samples = 12
twoag_nochange_samples = 11
twoag_samples = 23
t1_aea_any_increase = [1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0]
t1_2ag_code = [-1, -1, 1, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, -1]
t1_2ag_conditional = [0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

from fractions import Fraction as F
import math
# Table 1 row order: Antunes, Marin Bosch, Brellenthin 2017, Brellenthin 2019, Cedernaes,
# Crombie 2018, Crombie 2019, Crombie 2020, Feuerecker, Heyman, Meyer, Raichlen 2012,
# Raichlen 2013, Siebers, Sparling, Stensson, Stone. 2-AG code: 1 increase, 0 no change, -1 NA.
def pct(a, b):
    return F(100*a, b)
def rnd(x):
    return math.floor(x + F(1, 2))
assert len(t1_aea_any_increase) == acute_articles == len(t1_2ag_code) == len(t1_2ag_conditional)
# control: the row reading reproduces the text's AEA article count
assert sum(t1_aea_any_increase) == aea_increase_articles_text
measured = [c for c in t1_2ag_code if c >= 0]
assert len(measured) == twoag_articles_text
tab_inc = sum(measured); tab_nc = len(measured) - tab_inc
assert (tab_inc, tab_nc) == (6, 8)
unaccounted = twoag_articles_text - twoag_increase_articles_text - twoag_nochange_articles_text
assert unaccounted == 1
assert tab_nc == twoag_nochange_articles_text and tab_inc == twoag_increase_articles_text + 1
cond = sum(1 for c, f in zip(t1_2ag_code, t1_2ag_conditional) if c == 1 and f == 1)
assert cond == 2
assert twoag_increase_samples + twoag_nochange_samples == twoag_samples
sample_share = pct(twoag_increase_samples, twoag_samples)
art_text = pct(twoag_increase_articles_text, twoag_articles_text)
art_table = pct(tab_inc, twoag_articles_text)
assert rnd(sample_share) == 52 and rnd(art_text) == 36 and rnd(art_table) == 43
assert art_text < art_table < 50 < sample_share
# AEA sample denominator implied by the two printed percentages
cands = [N for N in range(6, 300)
         if rnd(pct(aea_nochange_samples, N)) == aea_nochange_pct
         and rnd(pct(aea_decrease_samples, N)) == aea_decrease_pct]
assert cands == [26, 27]
aea_sample = [pct(N - aea_nochange_samples - aea_decrease_samples, N) for N in cands]
assert [rnd(x) for x in aea_sample] == [81, 81]
aea_art = pct(aea_increase_articles_text, acute_articles)
assert rnd(aea_art) == 82
gap_art = [float(aea_art - art_text), float(aea_art - art_table)]
gap_samp = [float(x - sample_share) for x in aea_sample]
assert 46 < gap_art[0] < 47 and 39 < gap_art[1] < 40
assert all(28 < g < 30 for g in gap_samp)
print('2-AG increase: samples', float(sample_share), '% ; articles', float(art_text), 'or', float(art_table), '%')
print('AEA minus 2-AG gap, article level:', gap_art, ' sample level:', gap_samp)
