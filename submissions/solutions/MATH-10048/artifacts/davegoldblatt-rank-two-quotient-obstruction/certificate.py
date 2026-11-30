"""Exclude every finite group with a rank-two elementary abelian quotient from the Leinster search

A Leinster group G has sum of orders of its normal subgroups equal to 2|G|, counting G itself. For a surjection G→Q with kernel K, every normal subgroup of Q lifts to a different normal subgroup of G with order |K| times the order downstairs. For Q=C_p×C_p the normal subgroups include 0, Q, and p+1 distinct lines: all finite slopes and the vertical line. Their orders sum to 1+p(p+1)+p²=2p²+p+1. The lifted subgroups alone already exceed the target by (p+1)|K|.

Consequently the abelianization of a candidate is cyclic: a noncyclic finite abelian group has at least two cyclic invariant factors divisible by the same prime and maps onto C_p×C_p. This quotient obstruction is a necessary filter for the infinitude problem. Leinster's original paper gives the cyclic-abelianization result; the checker supplies explicit subgroup families and the excess at each tested prime.

Lean checks the strict normal-order excess after scaling by every positive kernel order. The subgroup and abelianization arguments appear above.

Run with Python 3.10 or later.
"""

from itertools import product
from math import isqrt
def primes(n):
    mark = bytearray([1]) * (n+1)
    mark[:2] = bytes(2)
    for p in range(2, isqrt(n)+1):
        if mark[p]:
            mark[p*p::p] = bytes((n-p*p)//p+1)
    return [p for p in range(2, n+1) if mark[p]]

for p in primes(79):
    points=set(product(range(p),repeat=2))
    lines=[{(x,m*x%p) for x in range(p)} for m in range(p)]+[{(0,y) for y in range(p)}]
    assert len({frozenset(s) for s in lines})==p+1
    assert set.union(*lines)==points
    assert all(len(s)==p for s in lines)
    assert 1+sum(map(len,lines))+len(points)-2*p*p==p+1
print("Rank-two elementary abelian quotient excess p+1 for every prime through 79.")
