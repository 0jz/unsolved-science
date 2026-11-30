"""Separate the dyadic Lucas subsequence into pairwise coprime candidates for Lucas primes

Write M=[[1,1],[1,0]]. The traces of M^n obey the Lucas recurrence with initial values 2,1, by M²=M+I. For any two-by-two matrix A, tr(A²)=tr(A)²−2det(A). Thus L_(2n)=L_n²−2(−1)^n. Set x_j=L_(2^j) for j≥1. Starting at x_1=3, this gives x_(j+1)=x_j²−2. Each term is odd and at least 3. Modulo x_j the later terms are respectively −2,2,2,…, so x_j is coprime to every subsequent term.

Each index in this infinite family contributes a previously absent prime divisor within the family. This distinction matters for the catalog question: a new prime divisor of a term need not be the entire term. The checker compares the iterated-squaring values to independently generated ordinary Lucas numbers and tests their pairwise gcds.

Lean verifies that the first iterate of x↦x²−2 is −2 modulo its starting value and every iterate from the second onward is 2.

Run with Python 3.10 or later.
"""

from math import gcd
from itertools import combinations
a,b=2,1;ordinary=[]
for _ in range(2**12+1):
    ordinary.append(a);a,b=b,a+b
x=3;sequence=[]
for j in range(1,13):
    assert x==ordinary[2**j]
    sequence.append(x);x=x*x-2
assert all(gcd(a,b)==1 for a,b in combinations(sequence,2))
assert sequence[:5]==[3,7,47,2207,4870847]
print("Lucas indices 2 through 4096 at powers of 2; all 66 gcds equal one.")
