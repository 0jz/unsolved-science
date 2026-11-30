"""Test the Wilson prime congruence from a half-factorial and its harmonic correction

Let p be odd, m=(p−1)/2 and H_m=Σ_(i=1)^m 1/i modulo p. Pair i with p−i in the factorial. In the ring modulo p² their product is −i²(1−p/i), and the product of the correction factors is 1−pH_m because cross terms contain p². This gives (p−1)!≡(−1)^m(m!)²(1−pH_m) modulo p². A Wilson prime is recognized when this residue is −1. The separate prime 2 fails directly.

The checker implements the half-factorial, harmonic inverses and the full factorial independently, compares their residues for every odd prime through 4000, and recovers exactly the three classical examples in the interval. The class of all Wilson primes is not classified by this finite count.

Lean verifies the general finite correction-product identity whenever p² vanishes and the paired-factor identity for any invertible factor.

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

found=[]
for p in primes(4000):
    if p==2:continue
    mod=p*p;m=(p-1)//2;half=1;harm=0
    for i in range(1,m+1):
        half=half*i%mod;harm=(harm+pow(i,-1,p))%p
    paired=(-1)**m*half*half*(1-p*harm)%mod
    direct=1
    for i in range(1,p):direct=direct*i%mod
    assert direct==paired
    if paired==mod-1:found.append(p)
assert found==[5,13,563]
print("Wilson primes through 4000:",found)
