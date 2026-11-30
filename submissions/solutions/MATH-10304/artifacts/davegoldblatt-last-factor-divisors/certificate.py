"""Complete a proposed Lehmer-number kernel with a finite divisor test for its last prime

For composite n with φ(n)|(n−1), n is squarefree: if p²|n then p|φ(n) but p∤n−1. It is odd since φ(n) is even for n>2. Fix a squarefree proper factor P>1 containing all prime factors except the largest q. Necessarily q−1 divides P−1, since q−1 divides Pq−1=P(q−1)+(P−1). Define h=(P−1)/(q−1). Exactly when q is prime, q exceeds every prime factor of P, and φ(P) divides P+h, the extension Pq satisfies the Lehmer divisibility, with index (P+h)/φ(P). This follows by dividing Pq−1 by q−1 before testing φ(P). Thus there is no unbounded search in the last factor at any fixed P. The equivalence refines a direct search and supplies no bound on admissible kernels.

Proof.lean proves the exact divisibility equivalence for every kernel and candidate last factor with the stated quotient.

Run with Python 3.10 or later.
"""

from math import isqrt,prod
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

for P in range(3,801,2):
    f=factor(P)
    if any(e>1 for e in f.values()):continue
    phi=prod(p-1 for p in f)
    def prime(q):return q>=2 and all(q%d for d in range(2,isqrt(q)+1))
    got={P*(d+1) for d in range(1,P) if (P-1)%d==0 and d+1>max(f) and prime(d+1) and (P+(P-1)//d)%phi==0}
    direct={P*q for q in range(max(f)+1,2*P+1) if prime(q) and (P*q-1)%(phi*(q-1))==0}
    assert got==direct
print("Every odd squarefree kernel P≤800 checked against direct primal extensions.")
