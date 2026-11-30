import math
from fractions import Fraction
n_participants = 650
pct_positive = 14.3
pct_mixed = 27.9
pct_negative = 57.7
stmt_negative = 749
stmt_positive = 180
stmt_mixed = 53
pos_symptom = 14
pos_sleep = 14
pos_unspecified = 153
neg_adverse = 316
neg_prescriber = 169
neg_withdrawal = 62
neg_ineffective = 11
neg_unspecified = 191
mixed_short_long = 28

from fractions import Fraction

def counts_for(tenths, N):
    # integer counts k whose share k/N prints (half-up, one decimal) as tenths/10 percent
    return [k for k in range(N + 1) if (2 * tenths - 1) * N <= 2000 * k < (2 * tenths + 1) * N]

t_pos, t_mix, t_neg = round(pct_positive * 10), round(pct_mixed * 10), round(pct_negative * 10)
assert (t_pos, t_mix, t_neg) == (143, 279, 577) and t_pos + t_mix + t_neg == 999

pos650 = counts_for(t_pos, n_participants)
mix650 = counts_for(t_mix, n_participants)
neg650 = counts_for(t_neg, n_participants)
assert pos650 == [93] and neg650 == [375] and mix650 == []
mixed_residual = n_participants - pos650[0] - neg650[0]
assert mixed_residual == 182 and Fraction(mixed_residual, n_participants) == Fraction(28, 100)
assert counts_for(278, n_participants) == [181] and counts_for(280, n_participants) == [182]

fits = []
for N in range(1, n_participants + 1):
    neg_ok = counts_for(t_neg, N)
    for a in counts_for(t_pos, N):
        for b in counts_for(t_mix, N):
            if N - a - b in neg_ok:
                fits.append((N, a, b, N - a - b))
assert max(fits) == (594, 85, 166, 343)
witness_uncategorised = n_participants - max(fits)[0]
assert witness_uncategorised == 56

neg_theme_sum = neg_adverse + neg_prescriber + neg_withdrawal + neg_ineffective + neg_unspecified
pos_theme_sum = pos_symptom + pos_sleep + pos_unspecified
assert neg_theme_sum == stmt_negative == 749
assert pos_theme_sum == 181 and pos_theme_sum - stmt_positive == 1
unspec_share_pos = Fraction(pos_unspecified, stmt_positive)
unspec_share_neg = Fraction(neg_unspecified, stmt_negative)
assert unspec_share_pos == Fraction(17, 20)
assert round(float(unspec_share_neg) * 100, 1) == 25.5
mixed_outside_theme = stmt_mixed - mixed_short_long
assert mixed_outside_theme == 25
print(mixed_residual, max(fits), witness_uncategorised, neg_theme_sum, pos_theme_sum, float(unspec_share_pos), round(float(unspec_share_neg), 4))
