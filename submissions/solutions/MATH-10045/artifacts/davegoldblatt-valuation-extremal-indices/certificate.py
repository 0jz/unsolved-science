"""Reduce a coset partition to prime-by-prime multiplicity constraints on its finite indices

Let disjoint left cosets g_iH_i partition G, with finite indices d_i. The intersection of the cores of the H_i has finite index (use the finite permutation actions on cosets) and lies in every H_i. In the quotient by that intersection count elements in each part to obtain Σ 1/d_i=1. Put L=lcm(d_i). For any prime p|L, at least two indices attain the largest p-adic valuation. Otherwise the sum Σ L/d_i=L has exactly one summand nonzero modulo p, an impossibility.

More precisely the sum of L/d_i over the indices attaining that maximum is zero modulo p. In particular if all d_i are powers of p, the largest index occurs a multiple of p times. This proves the repeated-index conclusion for that branch, but maximizing the same valuation need not give identical full indices in the mixed case. The checker builds disjoint covering systems by recursive residue-class splits, verifies each partition directly and checks the sharper congruence.

Lean checks the divisibility implication used to rule out a single exceptional summand. The finite quotient and valuation arguments are given above.

Run with Python 3.10 or later.
"""

from math import lcm
def split(classes,index,p):
    a,m=classes[index]
    return classes[:index]+[(a+j*m,p*m) for j in range(p)]+classes[index+1:]
def verify(classes):
    ds=[m for _,m in classes];L=lcm(*ds)
    assert all(sum(x%m==a for a,m in classes)==1 for x in range(L))
    for p in (2,3,5):
        if L%p:continue
        kept=[L//m for m in ds if L//m%p]
        assert len(kept)>=2 and sum(kept)%p==0
    return tuple(sorted(ds))
cases={};levels=[[(0,1)]]
for depth in range(4):
    nxt=[]
    for C in levels:
        for i in range(len(C)):
            for p in (2,3,5):
                D=split(C,i,p);key=verify(D)
                if key not in cases:
                    cases[key]=D;nxt.append(D)
    levels=nxt
assert (2,4,4) in cases and (2,6,6,6) in cases
print(len(cases),"distinct realized index multisets checked.")
