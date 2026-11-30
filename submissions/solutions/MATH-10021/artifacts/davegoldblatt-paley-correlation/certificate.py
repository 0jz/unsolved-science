"""Generate exact Hadamard certificates at every order p+1 with p prime and p≡3 modulo four

Let χ be the quadratic character of F_p, including χ(0)=0. For a≠0, Σ_x χ(x)χ(x+a)=−1. Indeed the number of solutions to y²=x(x+a) is p plus that sum. Under u=2x+a−2y and v=2x+a+2y this curve is uv=a², with p−1 solutions; the conversion is bijective since 2 is invertible. With Q_ij=χ(j−i) the correlation formula gives QQᵀ=pI−J. Also Qᵀ=−Q because χ(−1)=−1. Thus adjoining a border of +1 entries to Q−I gives mutually orthogonal sign rows. This is Paley's construction. Doubling by the block matrix [[H,H],[H,−H]] preserves orthogonality, extending these orders by every power of two. The checker uses independent dot products on all rows for primes through 199.

Lean checks the curve factorization over commutative rings and the inverse substitution over fields of characteristic other than two. Python checks matrix orthogonality at the indicated orders.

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

def verify(rows):
    # Integer bit sets encode +1; differing symbols contribute -1 to the inner product.
    bits=[sum((v==1)<<j for j,v in enumerate(r)) for r in rows];n=len(rows)
    assert all(len(r)==n and set(r)<={-1,1} for r in rows)
    assert all(2*(b^c).bit_count()==n for i,b in enumerate(bits) for c in bits[:i])
for p in primes(199):
    if p%4!=3:continue
    sq={a*a%p for a in range(1,p)}
    H=[[1]*(p+1)]+[[1]+[1 if (j-i)%p in sq else -1 for j in range(p)] for i in range(p)]
    verify(H)
    if p==11:verify([r+r for r in H]+[r+[-s for s in r] for r in H])
print("Paley witnesses checked for all primes p≡3 mod 4 through 199 and a doubled order-24 witness.")
