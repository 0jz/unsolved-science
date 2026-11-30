"""Certify every three-row arrangement problem in the full binary vector space of rank three

Each basis in F₂³ is an unordered triple of distinct nonzero vectors whose xor is nonzero. There are 28 such triples. Three row bases can be taken as an unordered multiset, since permuting rows preserves column independence. Permuting columns fixes the first row, leaving 36 arrangements of the other two rows per input. The script checks every arrangement of all 4,060 multisets, reports the minimum number of acceptable arrangements, and tests independence by a separate span enumeration. Repeated vectors in different rows represent distinct parallel copies if disjoint bases are required. This settles all rank-three binary represented inputs, including submatroids of the full seven-point space, without a conclusion for general matroids.

Run with Python 3.10 or later.
"""

from itertools import combinations, combinations_with_replacement,permutations
from math import comb
def basis(row):return len(set(row))==3 and bool(row[0]^row[1]^row[2])
def full_span(row):
    s={0}
    for v in row:s|={a^v for a in s}
    return len(s)==8
rows=[r for r in combinations(range(1,8),3) if basis(r)]
assert len(rows)==28
for r in combinations_with_replacement(range(1,8),3):assert basis(r)==full_span(r)
small=36;count=0
for a,b,c in combinations_with_replacement(rows,3):
    ways=sum(all(basis(col) for col in zip(a,u,v)) for u in permutations(b) for v in permutations(c))
    assert ways>0;small=min(small,ways);count+=1
assert count==comb(30,3)
print(count,"three-row types; minimum successful fixed-first-row arrangements:",small)
