"""Classify the admissible three-prime patterns of least diameter and their exceptional translates

Normalize three distinct shifts to {0,a,b} with 0<a<b. Admissibility means the shifts omit some residue modulo every prime. No p≥5 can be covered by only three shifts. The p=2 condition says a,b are even, and the p=3 condition says the three residues are not all different. If a prime p is covered, any all-prime translate must have one of its entries equal to p, leaving at most three exceptional translations.

At diameter at most six the only admissible triples are {0,2,6} and {0,4,6}. The only triple of odd primes with smaller diameter is (3,5,7). Allowing 2 also gives (2,3,5), (2,3,7), and (2,5,7) at diameter less than six. These exceptions to local filtering are enumerated directly. The check compares the two-prime test with exhaustive residue testing of every three-shift pattern of diameter at most 60 and lists bounded prime-bearing translations of the two admissible patterns. Infinitude of either translate family is a separate question.

Run with Python 3.10 or later.
"""

from itertools import combinations
from math import isqrt
def primes(n):
    mark = bytearray([1]) * (n+1)
    mark[:2] = bytes(2)
    for p in range(2, isqrt(n)+1):
        if mark[p]:
            mark[p*p::p] = bytes((n-p*p)//p+1)
    return [p for p in range(2, n+1) if mark[p]]

P=primes(10060);S=set(P)
valid=[]
for a,b in combinations(range(1,61),2):
    got=all(len({0,a%p,b%p})<p for p in primes(61))
    assert got==(not(a%2 or b%2) and len({0,a%3,b%3})<3)
    if b<=6 and got:valid.append((a,b))
assert valid==[(2,6),(4,6)]
short=[t for t in combinations(primes(13),3) if t[-1]-t[0]<6]
assert short==[(2,3,5),(2,3,7),(2,5,7),(3,5,7)]
for a,b in valid:
    offsets=[p for p in P if p<=10000 and p+a in S and p+b in S]
    print((0,a,b),len(offsets),"prime translates with first entry at most 10000.")
