"""An explicit additive basis has exactly one representation on every odd integer above two

The card asks that representation counts tend to infinity. Let B consist of all positive odd integers together with 2. Every even integer ≥2 is a sum of two odd members and every odd integer ≥3 is 2 plus an odd member. Thus B is an asymptotic basis of order two, yet every odd integer ≥3 has exactly one unordered representation. At even n=2m the odd-odd representations are m ordered pairs or ceil(m/2) unordered pairs, with the extra 2+2 at n=4. Hence the representation function is unbounded without tending to infinity. Counting ordered pairs instead merely doubles the bounded odd subsequence.

Proof.lean proves every n≥2 is represented and classifies every representation at odd n.

Run with Python 3.10 or later.
"""

from itertools import combinations_with_replacement
limit=1000
B=[n for n in range(1,limit) if n==2 or n%2]
counts=[0]*(limit+1)
for a,b in combinations_with_replacement(B,2):
    if a+b<=limit:counts[a+b]+=1
for n in range(2,limit+1):
    expected=1 if n%2 else ((n//2+1)//2)+(n==4)
    assert expected==counts[n]
print("All 999 positive targets from 2 to 1000 match the exact count.")
