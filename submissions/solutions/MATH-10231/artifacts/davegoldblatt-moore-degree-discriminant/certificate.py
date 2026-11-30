"""Exclude diameter-two Moore-bound equality at every degree except 2, 3, 7 and 57

For d≥2 the radius-two count gives at most d²+1 vertices. Equality at every root forces regularity and unique paths of length at most two, so the adjacency matrix obeys A²+A=(d−1)I+J. The eigenvalue d occurs once by connectedness. On the remaining d² dimensions the two eigenvalues are (−1±√(4d−3))/2. Trace zero gives their multiplicity difference d(d−2)/√(4d−3). For d≠2 this is a nonzero integer, so t=√(4d−3) is an integer dividing d(d−2). Since 16d(d−2)=(t²+3)(t²−5), t divides 15. The positive divisors yield d=1,3,7,57; degree one is outside the premise. This is the Hoffman–Singleton necessary condition, not a construction at 57. The checker reconstructs the multiplicities exactly and verifies the matrix identity on a 5-cycle and Petersen graph.

Run with Python 3.10 or later.
"""

from itertools import combinations
for t in (1,3,5,15):
    d=(t*t+3)//4
    if d==1: continue
    diff=d*(d-2)//t
    m=(d*d+diff)//2
    assert 2*d+m*(-1+t)+(d*d-m)*(-1-t)==0
def check(adj,d):
    assert len(adj)==d*d+1
    for i,s in enumerate(adj):
        for j,t in enumerate(adj):
            assert len(s&t)+(j in s)==1+(d-1)*(i==j)
check([{(i-1)%5,(i+1)%5} for i in range(5)],2)
vertices=list(combinations(range(5),2))
check([{j for j,t in enumerate(vertices) if set(s).isdisjoint(t)} for s in vertices],3)
print("Integer-discriminant degrees 3,7,57; irrational exception 2.")
