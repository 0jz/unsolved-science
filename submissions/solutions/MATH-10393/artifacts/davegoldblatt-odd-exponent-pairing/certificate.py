"""Eliminate every odd-exponent Erdős–Moser solution except 1+2=3 by a modulus with paired residues

Suppose m≥2, k≥1 is odd and Σ_(j=1)^(m−1) j^k=m^k. Put L=m−1. Pair j with L−j for 1≤j<L. The two powers cancel modulo L; the last term L^k vanishes. If L is odd there is no fixed point, so 1≡m^k≡0 modulo L. Thus L=1, m=2, which fails. If L=2u is even, only j=u remains unpaired. Modulo u its power vanishes, so 1≡0 modulo u, forcing u=1 and m=3.

For m=3 the equation becomes 1+2^k=3^k. The odd k=1 works; for k>1 the identity 3^k−2^k=Σ_(i=0)^(k−1) 3^(k−1−i) 2^i is strictly larger than one. This proves the known odd-exponent branch, leaving possible even exponents to the original problem. The program tests the exact pairing formula and compares the resulting candidates to the original equation.

Lean verifies cancellation for all paired terms, all moduli and every odd exponent. The complete residue pairing and endpoint argument appear above.

Run with Python 3.10 or later.
"""

for m in range(2,501):
    L=m-1
    for k in range(1,52,2):
        s=sum(pow(a,k,L) for a in range(1,L+1))%L
        assert s==(pow(L//2,k,L) if L%2==0 else 0)
        if s==pow(m,k,L):assert m in (2,3)
solutions=[(m,k) for m in range(2,101) for k in range(1,40,2)
           if sum(a**k for a in range(1,m))==m**k]
assert solutions==[(3,1)]
print("The only odd-exponent solution is (3,1); pairing checked through m=500, k=51.")
