import math
from fractions import Fraction
nct_ids = [3090971, 2839720, 2728388, 2332902, 1682811, 1412892, 1031901, 865644, 657202]
mech_code = [1, 2, 3, 4, 3, 4, 4, 5, 6]
completed = [0, 0, 0, 1, 0, 1, 1, 1, 1]
title_plexiform = [0, 0, 0, 0, 0, 1, 0, 0, 0]
title_cutaneous_or_dermal_nf = [1, 1, 1, 0, 1, 0, 0, 1, 0]
abstract_target_codes = [4, 2, 7]

# mech_code: 1 NSAID, 2 MEK, 3 photosensitizer, 4 mTOR, 5 TLR 7/8, 6 VEGF; 7 = c-KIT (abstract only)
# rows are in Table 1 order; title flags are literal readings of the printed study names
n = len(nct_ids)
assert n == 9 == len(mech_code) == len(completed) == len(title_plexiform) == len(title_cutaneous_or_dermal_nf)
assert nct_ids == sorted(nct_ids, reverse=True)
MEK, PHOTO, MTOR, CKIT = 2, 3, 4, 7
def tally(keep, code):
    return sum(1 for m, k in zip(mech_code, keep) if k and m == code)
def done(keep):
    return sum(1 for c, k in zip(completed, keep) if k and c)
printed = [1]*n
no_plex = [1 - p for p in title_plexiform]
strict = title_cutaneous_or_dermal_nf
assert all(not (p and s) for p, s in zip(title_plexiform, strict))
assert (sum(printed), sum(no_plex), sum(strict)) == (9, 8, 5)
# leading mechanism under each inclusion rule
assert (tally(printed, MTOR), tally(printed, PHOTO)) == (3, 2)
assert max(mech_code.count(c) for c in set(mech_code)) == mech_code.count(MTOR) == 3
assert (tally(no_plex, MTOR), tally(no_plex, PHOTO)) == (2, 2)
assert (tally(strict, MTOR), tally(strict, PHOTO), tally(strict, MEK)) == (0, 2, 1)
# completed trials under each rule
assert (done(printed), done(no_plex), done(strict)) == (5, 4, 1)
# abstract's named targets versus table rows: mTOR, MEK, c-KIT
assert [mech_code.count(c) for c in abstract_target_codes] == [3, 1, 0]
print('rows:', sum(printed), sum(no_plex), sum(strict))
print('mTOR rows:', tally(printed, MTOR), tally(no_plex, MTOR), tally(strict, MTOR))
print('completed:', done(printed), done(no_plex), done(strict))
