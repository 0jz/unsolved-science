"""Reduce Fortune’s conjecture to finding a prime strictly inside a next-prime-square window

Let P=p# and q be the next prime. Let m>1 be the least integer such that P+m is prime. A prime factor r≤p of m would divide both P and P+m, which exceeds r. Thus every prime factor of m is at least q. If there is a prime in [P+2,P+q²), then m<q² and m must be prime: any composite with all prime factors at least q is at least q². Equivalently every counterexample forces the entire interval [P+2,P+q²) to be prime-free.

This local prime-gap criterion is sufficient, with an explicit endpoint. The checker finds each first prime by trial division, including when P+1 is prime, which Fortune's definition excludes. It verifies the criterion and minimality for the first ten primorials.

Lean checks the prime-factor exclusion and the general next-square-window primality implication.

Run with Python 3.10 or later.
"""

from math import isqrt,prod
def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
primes=[i for i in range(2,32) if prime(i)]
offsets=[]
for j,q in enumerate(primes[1:],1):
    P=prod(primes[:j]);m=next(m for m in range(2,q*q) if prime(P+m))
    assert prime(m) and all(not prime(P+k) for k in range(2,m))
    offsets.append(m)
assert offsets==[3,5,7,13,23,17,19,23,37,61]
print("First ten primorial offsets:",offsets)
