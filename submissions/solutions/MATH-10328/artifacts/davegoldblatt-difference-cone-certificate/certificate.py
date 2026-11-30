"""Certify an entire finite Gilbreath triangle after the differences enter a two-value tail

For the prime row the first number is even and all later primes odd. The first difference row therefore has odd first entry and even tail, and absolute differencing preserves that parity pattern. More strongly, if a row begins with 1 and all remaining entries are 0 or 2, its next row has exactly the same property. Thus checking left entries to that row and checking its whole tail certifies all deeper first entries under a finite prefix. The program supplies the first such certificate on the first 10,000 primes and verifies the rule against a direct full triangle for a shorter prefix. This finite test follows the stabilization principle in Odlyzko's work and gives no assertion for the infinite tail.

Run with Python 3.10 or later.
"""

from math import isqrt
def primes(n):
    mark = bytearray([1]) * (n+1)
    mark[:2] = bytes(2)
    for p in range(2, isqrt(n)+1):
        if mark[p]:
            mark[p*p::p] = bytes((n-p*p)//p+1)
    return [p for p in range(2, n+1) if mark[p]]

def diff(row):return [abs(x-y) for x,y in zip(row,row[1:])]
p=primes(110000)[:10000];assert len(p)==10000
row=p
for level in range(1,len(p)):
    row=diff(row);assert row[0]==1
    if all(x in (0,2) for x in row[1:]):break
assert len(row)>1
short=p[:150]
for _ in range(149):
    short=diff(short);assert short[0]==1
print("First stable certificate at order",level,"for 10,000 input primes.")
