"""Decide which Fermat number a proposed repeated prime divisor could divide

For odd prime q, let d=ord_q(2). Then q divides a Fermat number F_n=2^(2^n)+1 exactly if d=2^(n+1). Indeed 2^(2^n) must have order two and thus equal −1 in the prime field. This determines n uniquely. Moreover q²|F_n exactly when ord_{q²}(2)=d: the unique square root of 1 of order two modulo q² is −1, by factoring (u−1)(u+1). Since d|q−1 and q is coprime to (q−1)/d, this is equivalent to 2^(q−1)≡1 mod q². Thus repeated factors must be base-two Wieferich primes of power-of-two order; Fermat numbers themselves need never be constructed in this test. The program excludes all candidate prime square factors q≤100,000, independent of the Fermat index.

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

ps=primes(100000)
wieferich=[]
for q in ps[1:]:
    if pow(2,q-1,q*q)!=1:
        continue
    d=q-1
    for p in ps:
        if p>d:
            break
        while d%p==0 and pow(2,d//p,q)==1:
            d//=p
    wieferich.append((q,d))
    assert d & (d-1)
assert [q for q,d in wieferich]==[1093,3511]
for q in ps[1:100]:
    for n in range(8):
        if pow(2,2**n,q)==q-1:
            assert (pow(2,2**n,q*q)==q*q-1)==(pow(2,q-1,q*q)==1)
print("Wieferich primes and excluded orders:",wieferich)
