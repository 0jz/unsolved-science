"""The closed degree threshold admits a nine-vertex counterexample to the catalog’s overfull conjecture

Delete one vertex from the Petersen graph. The resulting simple graph has 9 vertices, 12 edges, maximum degree 3 and edge-chromatic number 4. For every vertex subset S the induced edge count is at most 3 floor(|S|/2). Any subgraph with maximum degree 3 has at most that many edges as well. Thus the catalog's non-strict threshold admits a class-2 graph with no overfull witness. The checker enumerates all 512 vertex sets and backtracks through every possible three-edge-color assignment before verifying a four-color assignment.

The literature identifies the vertex-deleted Petersen graph as an exceptional graph in edge coloring and gives the strict version of the Overfull Conjecture. The certificate concerns this boundary only.

Run with Python 3.10 or later.
"""

from itertools import combinations
V=list(combinations(range(5),2))[1:]
E=[(i,j) for i,j in combinations(range(len(V)),2) if set(V[i]).isdisjoint(V[j])]
assert len(V)==9 and len(E)==12 and max(sum(i in e for e in E) for i in range(9))==3
for s in range(1<<9):
    assert sum((s>>i)&(s>>j)&1 for i,j in E)<=3*(s.bit_count()//2)

def coloring(k):
    used=[0]*9
    def search(i):
        if i==len(E): return []
        a,b=E[i]
        for color in range(k):
            bit=1<<color
            if (used[a]|used[b])&bit: continue
            used[a]|=bit; used[b]|=bit
            tail=search(i+1)
            if tail is not None: return [color]+tail
            used[a]^=bit; used[b]^=bit
        return None
    return search(0)

assert coloring(3) is None
witness=coloring(4)
assert witness and all(witness[i]!=witness[j] for i,j in combinations(range(12),2) if set(E[i])&set(E[j]))
print("No three-edge-coloring; four-color edge labels:",witness)
