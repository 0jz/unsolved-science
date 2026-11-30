"""Normalize sign matrices to binary minors and certify the exact determinant optimum at order five

Multiply rows and columns by signs to make the first row and first column all +1. Subtract the first row from all others and expand in the first column. The remaining (n−1)-square block has entries 0 or −2, so the maximal absolute sign determinant of order n equals 2^(n−1) times the maximal absolute binary determinant of order n−1. This is an equivalence in both directions by bordering any binary matrix. It also exposes the missing order parameter in an unqualified 'largest determinant' question. Exhaustion of all 65,536 four-by-four binary matrices gives maximum 3, hence the sign maximum 48 at order five. The script checks a lifted maximizing witness independently. These are known benchmark values, not new determinant records.

Run with Python 3.10 or later.
"""

from itertools import permutations
from collections import Counter
from math import prod
def terms(n):
    return [(p,(-1)**sum(p[i]>p[j] for i in range(n) for j in range(i+1,n))) for p in permutations(range(n))]
T=terms(4);counts=Counter();best=None
for mask in range(65536):
    v=sum(s for p,s in T if all(mask>>(4*i+j)&1 for i,j in enumerate(p)))
    counts[abs(v)]+=1
    if abs(v)==3:best=mask
assert max(counts)==3 and sum(counts.values())==65536
S=[[1]*5]+[[1]+[1-2*((best>>(4*i+j))&1) for j in range(4)] for i in range(4)]
assert abs(sum(s*prod(S[i][j] for i,j in enumerate(p)) for p,s in terms(5)))==48
print("Binary absolute determinant histogram:",sorted(counts.items()),"maximizing sign matrix:",S)
