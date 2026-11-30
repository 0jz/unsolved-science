"""Decide the fixed-divisor hypothesis for an integer polynomial from one block of consecutive values

Let f∈Z[X] have degree d and take any d+1 consecutive values beginning at t. Their gcd g divides every finite difference Δ^j f(t), since each is an integer linear combination of those values. Newton's interpolation identity f(t+h)=Σ_(j=0)^d binom(h,j) Δ^j f(t) holds as a polynomial identity (both sides agree for h=0,…,d). The binomial values are integers also for negative h since binom(−m,j)=(−1)^j binom(m+j−1,j). Thus g divides every value on Z, and the reverse divisibility follows from the sampled block. The same fixed divisor is obtained over positive inputs by taking t=1.

For example X²+X+2 is primitive and irreducible since its discriminant is −7, yet its fixed divisor is 2. Coefficient gcd alone therefore cannot test the hypothesis. The checker verifies Newton reconstruction including negative inputs, exact block gcds under translation, and examples with three different fixed divisors. This finite test checks one prerequisite of Bunyakovsky's conjecture.

Lean verifies the exact fixed-divisor characterization for X²+X+2. The general degree-d block criterion is proved above.

Run with Python 3.10 or later.
"""

from math import comb,gcd
from itertools import product
def evalpoly(co,x):
    r=0
    for a in reversed(co):r=r*x+a
    return r
def choose(h,j):
    return comb(h,j) if h>=j else (0 if h>=0 else (-1)**j*comb(-h+j-1,j))
def check(co):
    d=len(co)-1;g0=gcd(*(evalpoly(co,x) for x in range(1,d+2)))
    for t in (-9,0,1,7):
        row=[evalpoly(co,t+j) for j in range(d+1)]
        assert gcd(*row)==g0
        dif=[]
        while row:
            dif.append(row[0]);row=[b-a for a,b in zip(row,row[1:])]
        for h in range(-12,13):assert evalpoly(co,t+h)==sum(choose(h,j)*v for j,v in enumerate(dif))
    return g0
assert [check(c) for c in [(2,1,1),(41,1,1),(0,2,-3,1)]]==[2,1,6]
for c in product(range(-2,3),repeat=4):
    if c[-1]:check(c)
print("500 cubic coefficient vectors, bipolar Newton reconstruction and shifted gcds checked.")
