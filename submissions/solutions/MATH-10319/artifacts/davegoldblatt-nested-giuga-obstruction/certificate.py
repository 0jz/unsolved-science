"""A Giuga number cannot be enlarged by just one prime factor

Let N be composite with p | N/p−1 for every p|N. This excludes squared prime factors, since p²|N would give N/p≡0 modulo p. Suppose a larger Giuga number M is divisible by N, and write M=Nt. For each p|N, (M/p)≡(N/p)t≡t modulo p, so t≡1 mod N. In particular M≥N(N+1). If t=q is prime, the condition at q also gives q|N−1. This contradicts q≥N+1. Thus every proper extension must introduce at least two new distinct primes. This excludes a direct one-factor construction of infinitely many Giuga numbers without excluding other constructions.

Run with Python 3.10 or later.
"""

from itertools import combinations
from math import prod
primes=[2,3,5,7,11,13,17,19,23,29,31,37,41]
found=[]
for r in range(2,len(primes)+1):
    for ps in combinations(primes,r):
        n=prod(ps)
        if all((n//p-1)%p==0 for p in ps):
            found.append((n,set(ps)))
assert {30,858,1722}.issubset({n for n,_ in found})
for a, aa in found:
    for b, bb in found:
        if aa < bb:
            assert b%a==0 and (b//a-1)%a==0 and len(bb-aa)>=2
    for p in primes:
        if p not in aa:
            m=a*p
            assert any((m//q-1)%q for q in aa|{p})
print("Giuga witnesses supported on primes ≤41:", [n for n,_ in found])
