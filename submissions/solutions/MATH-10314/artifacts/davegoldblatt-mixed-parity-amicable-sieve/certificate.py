"""Reduce opposite-parity amicable pairs to two lists of square kernels

If a is odd and b even and the two are amicable, σ(a)=σ(b)=a+b is odd. By multiplicativity, σ(n) is odd exactly when every odd prime exponent of n is even. Hence a must be an odd square and b=2^v t² with v≥1 and t odd. In particular both even squares and twice even or odd squares must remain eligible. For each odd square a the only possible partner is b=σ(a)−a. This gives a finite decision procedure bounded solely by the odd member, even if b lies beyond the bound. The script checks all odd squares a≤10^8 using σ(r²) from the factors of r and an independent divisor sum if the even partner passes the kernel test. Te Riele states the defining two divisor-sum equalities.

Run with Python 3.10 or later.
"""

from math import prod, isqrt
def factor(n):
    f = {}
    d = 2
    while d*d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        f[n] = 1
    return f

def sigma(n):
    return prod((p**(e+1)-1)//(p-1) for p,e in factor(n).items())

survivors=[]
for r in range(3,10001,2):
    a=r*r
    sa=prod((p**(2*e+1)-1)//(p-1) for p,e in factor(r).items())
    b=sa-a
    if b<=0 or b%2:
        continue
    odd=b
    while odd%2==0:
        odd//=2
    if isqrt(odd)**2==odd:
        survivors.append((a,b))
        assert sigma(b)!=a+b
assert sigma(220)==sigma(284)==504
print("Odd members through 10^8; kernel survivors checked:", len(survivors))
