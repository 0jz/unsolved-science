"""An exact 84-vertex matrix feasibility system for Conway’s 99-graph

Fix a root and its 14 neighbors. Their induced graph is a matching P, since each adjacent pair has one common neighbor. Each remaining vertex has exactly two parents, which cannot be partners in P. Each nonmatched parent pair has the root and exactly one outer common neighbor. Hence the 84 outer vertices are indexed by the nonmatched pairs. Let B be the parent-by-pair incidence matrix. The remaining unknown is a symmetric binary zero-diagonal matrix C on pairs. The two equations PB+BC+B=2J and BᵀB+C²+C=12I+2J are necessary and sufficient. Indeed the full adjacency matrix in root, parent, outer order is [[0,1,0],[1,P,B],[0,Bᵀ,C]]. Its other blocks in A²+A=12I+2J follow from the matching and the indexing. Diagonal entries force the degree; off-diagonal entries give the required common-neighbor counts. The number of outer neighbors involving a given parent is read directly from the first equation.

The structural reduction appears in the cited work. This artifact supplies an independent explicit block-equation implementation calibrated on the 3×3 rook graph with parameters (9,4,1,2), where 12I becomes 2I. Deleting an outer edge must fail the verifier.

Run with Python 3.10 or later.
"""

from itertools import combinations

def equations(k,adj):
    labels=[t for t in combinations(range(k),2) if t[1] != (t[0]^1)]
    assert len(labels)==k*(k-2)//2
    for i,s in enumerate(labels):
        for p in range(k):
            if sum(p in labels[j] for j in adj[i])+(p in s)+((p^1) in s)!=2: return False
        for j,t in enumerate(labels):
            if len(set(s)&set(t))+len(adj[i]&adj[j])+(j in adj[i])!=2+(k-2)*(i==j): return False
    return True

# Neighbors of (0,0) are (0,1),(0,2),(1,0),(2,0).
labels=[(a,b) for a in (0,1) for b in (2,3)]
adj=[{j for j,t in enumerate(labels) if t!=s and len(set(s)&set(t))==1} for s in labels]
assert equations(4,adj)
u,v=0,next(iter(adj[0]));adj[u].remove(v);adj[v].remove(u)
assert not equations(4,adj)
assert len([s for s in combinations(range(14),2) if s[1]!=(s[0]^1)])==84
print("Rook positive and edge-deletion negative controls passed; 84 outer vertices for k=14.")
