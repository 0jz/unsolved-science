"""Solve the Thomson energy problem through four particles with the exact equality conditions

For N≥2 unit vectors on the ordinary sphere, the sum of squared chord distances over unordered pairs is N²−|Σx_i|²≤N². Since s↦s^(−1/2) is strictly convex and decreasing for positive s, Jensen's inequality bounds the Coulomb energy below by C(N,2)/sqrt(2N/(N−1)). Equality requires zero centroid and all distances equal. Equivalently the Gram matrix has diagonal one and off-diagonal −1/(N−1). It equals N/(N−1) times the projection orthogonal to the all-ones vector and has rank N−1, so it can be realized in R³ precisely for N≤4. This yields the antipodal pair, equilateral triangle and regular tetrahedron, each unique up to orthogonal transformations. Coincident particles have infinite energy. These are classical simplex cases of spherical energy minimization; the lower bound is unattainable beyond four.

Run with Python 3.10 or later.
"""

from fractions import Fraction as F
from math import comb
for n in range(2,11):
    G=[[F(1) if i==j else F(-1,n-1) for j in range(n)] for i in range(n)]
    assert all(sum(r)==0 for r in G)
    for i in range(n):
        for j in range(n):
            assert sum(G[i][k]*G[k][j] for k in range(n))==F(n,n-1)*G[i][j]
    projections_rank=sum(G[i][i] for i in range(n))*F(n-1,n)
    assert projections_rank==n-1
    if n<=4:print(n,"rank",projections_rank,"exact minimum squared energy",F(comb(n,2)**2*(n-1),2*n))
