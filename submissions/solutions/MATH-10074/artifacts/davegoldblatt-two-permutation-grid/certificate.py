"""Reduce saturation of the no-three-in-line grid bound to two disjoint permutations

At most two selected points can lie in a row or column. Equality at 2n forces every row and every column to have occupancy two. Regard selected cells as edges from row vertices to column vertices. The resulting simple bipartite graph has degree two everywhere and thus consists of even cycles. Alternating their colors yields two disjoint perfect matchings, hence two disjoint permutations. Conversely, such a pair saturates the bound exactly when every triple of cells has nonzero affine determinant. The checker searches row pairs with column-capacity and determinant pruning, and reconstructs the two matchings for each witness. It certifies the known optima 2n for 2≤n≤8; it does not establish saturation at every order.

Run with Python 3.10 or later.
"""

from itertools import combinations
def det(a,b,c):return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
for n in range(2,9):
    def go(row,points,counts):
        if row==n:return points
        for i,j in combinations(range(n),2):
            if max(counts[i],counts[j])>=2:continue
            new=((row,i),(row,j))
            if any(det(a,b,c)==0 for a,b in combinations(points,2) for c in new):continue
            nxt=counts.copy();nxt[i]+=1;nxt[j]+=1
            ans=go(row+1,points+new,nxt)
            if ans:return ans
    pts=go(0,(),[0]*n)
    assert len(pts)==2*n and all(det(*t)!=0 for t in combinations(pts,3))
    # Explicitly alternate each row-column cycle.
    unseen=set(pts);match=set()
    while unseen:
        edge=next(iter(unseen));first=True
        while edge in unseen:
            unseen.remove(edge)
            if first:match.add(edge)
            i,j=edge
            edge=next(e for e in pts if e!=edge and (e[1]==j if first else e[0]==i))
            first=not first
    for M in (match,set(pts)-match):assert len({i for i,j in M})==len({j for i,j in M})==n
    print(n,sorted(pts))
