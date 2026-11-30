"""Generate infinitely many adjacent-row binomial collisions by an explicit Pell recurrence

For indices n=m+k, clearing factorials in C(n+1,k+1)=C(n,k+2) gives m²−(k+3)m−(k+1)(k+2)=0. Its discriminant u²=5k²+18k+17 is equivalent to X²−5u²=−4 with X=5k+9. Starting at (X,u)=(29,13), multiply by the positive norm-one unit 161+72√5. The recurrence preserves X≡4 mod 5 and preserves the parity of X and u, so k=(X−9)/5 and m=(k+3+u)/2 remain integers. They increase strictly. Distinct interior entries, their reflected entries, and the two positions in the row indexed by their value give at least six occurrences. Here k≥4, m>k+4 because u>k+5 (square both sides); in particular neither interior position is fixed by reflection. This recovers a subfamily of Singmaster’s published sixfold repetitions and gives no upper bound on multiplicities.

Proof.lean verifies both discriminant equivalences and preservation of the Pell norm by the recurrence.

Run with Python 3.10 or later.
"""

from math import comb
x, u = 29, 13
for i in range(80):
    assert x*x-5*u*u == -4 and (x-9)%5 == 0
    k=(x-9)//5
    assert (k+3+u)%2 == 0
    m=(k+3+u)//2
    n=m+k
    assert m*(m-1) == (n+1)*(k+2) and m>k+4
    if i < 2:
        value=comb(n+1,k+1)
        assert value == comb(n,k+2)
        positions={(n+1,k+1),(n+1,n-k),(n,k+2),(n,n-k-2),(value,1),(value,value-1)}
        assert len(positions)==6 and all(comb(r,c)==value for r,c in positions)
    x,u=161*x+360*u,72*x+161*u
print("80 exact Pell steps; first coefficient 3003; first two six-position witnesses verified.")
