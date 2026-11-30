"""Evaluate exact Gauss disk counts from grouped divisor quotients and independent lattice columns

Let N(T) count lattice points of squared norm at most the nonnegative integer T. The Jacobi two-square formula gives r₂(n)=4Σ_(d|n)χ₄(d), with χ₄ values 1,0,−1,0 on residues 1,2,3,0. Summing over n≤T gives N(T)=1+4Σ_(d≤T)χ₄(d)⌊T/d⌋. For the first remaining d=l, the quotient q is constant until r=⌊T/q⌋. The partial character sum through t is 1 for t≡1,2 modulo 4 and 0 otherwise. A whole interval contributes q(S(r)−S(l−1)). There are at most 2⌊√T⌋+1 distinct quotients by splitting at √T.

Independently sum columns, with 2⌊√(T−x²)⌋+1 lattice points at x, counting positive and negative x. The computations must agree also at exact square boundaries, which contribute axis points. Both methods use integer square roots and return the exact count; for real radius R take T=⌊R²⌋. This provides a discrepancy-evaluation kernel without a bound on the asymptotic error exponent.

Run with Python 3.10 or later.
"""

from math import isqrt
def summatory(t):return int(t%4 in (1,2))
def grouped(T):
    l=1;total=1;steps=0
    while l<=T:
        q=T//l;r=T//q
        total+=4*q*(summatory(r)-summatory(l-1))
        l=r+1;steps+=1
    assert steps<=2*isqrt(T)+1
    return total
def columns(T):
    return 2*isqrt(T)+1+2*sum(2*isqrt(T-x*x)+1 for x in range(1,isqrt(T)+1))
tests=set(range(12001))|{k*k+e for k in (1000,4096,9999,42031) for e in (-1,0,1)}
for T in sorted(tests):assert grouped(T)==columns(T)
assert [grouped(t) for t in range(6)]==[1,5,9,9,13,21]
print(len(tests),"exact disk counts agree; N(42031^2) =",grouped(42031**2))
