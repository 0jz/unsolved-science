"""Recover all positive two-fifth-power representations of a fixed integer by two exact square tests per divisor

Write S=x⁵+y⁵ with 1≤x≤y, d=x+y, u=y−x. Odd factorization gives d|S. Expanding (d−u)⁵+(d+u)⁵ gives 16S=d(d⁴+10d²u²+5u⁴), hence 16S/d+4d⁴=5(d²+u²)². Conversely enumerate positive d|S, require (16S/d+4d⁴)/5 to be an integer square v², then require v−d² to be a nonnegative square u², with u<d and u≡d modulo 2. These conditions recover x=(d−u)/2,y=(d+u)/2, and reversing the identity proves the target equation. Each unordered representation is recovered once.

The checker compares the procedure with direct pair enumeration for every S≤50,000, including repeated summands, and rechecks nine larger constructed values. This removes pairwise searching for a given target while leaving existence of a target with multiple representations open.

Lean proves the fifth-power factorization and the completed-square identity in any commutative ring, and its converse for integer target sums.

Run with Python 3.10 or later.
"""

from math import isqrt
from itertools import product
def divisors(n):
    for i in range(1,isqrt(n)+1):
        if n%i==0:
            yield i
            if i*i!=n:yield n//i
def recover(S):
    pairs=set()
    for d in divisors(S):
        z=16*(S//d)+4*d**4
        if z%5:continue
        v=isqrt(z//5)
        if 5*v*v!=z or v<d*d:continue
        u=isqrt(v-d*d)
        if u*u!=v-d*d or u>=d or (u-d)%2:continue
        x,y=(d-u)//2,(d+u)//2
        assert x**5+y**5==S
        pairs.add((x,y))
    return pairs
direct={}
for y in range(1,10):
    for x in range(1,y+1):direct.setdefault(x**5+y**5,set()).add((x,y))
for S in range(1,50001):assert recover(S)==direct.get(S,set())
for x,y in product((3,7,13),(23,41,55)):
    assert (x,y) in recover(x**5+y**5)
print("All 50,000 target sums and nine larger witnesses checked.")
