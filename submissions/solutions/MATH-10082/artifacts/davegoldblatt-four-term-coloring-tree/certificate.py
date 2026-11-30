"""Reproduce W(2,4)=35 by counting all progression-free binary colorings on the boundary intervals

Color positions in increasing order. At the moment position j receives color c, a monochromatic four-term progression is first created exactly when j−d,j−2d,j−3d have color c for some positive d≤j/3. Thus rejecting an extension precisely at this test preserves every valid partial coloring and drops only impossible prefixes. Fix the initial color by symmetry; multiply the resulting counts by two. Every length-35 coloring contains a monochromatic progression and a length-34 witness survives. This recovers Chvátal's known W(2,4)=35 and supplies the entire distribution of extendible prefixes by length, alongside an explicit witness.

Run with Python 3.10 or later.
"""

def census(n,k):
    masks=[[sum(1<<(j-i*d) for i in range(1,k)) for d in range(1,j//(k-1)+1)] for j in range(n)]
    totals=[0]*(n+1);witness={}
    def visit(j,red,blue):
        totals[j]+=1
        if j not in witness:witness[j]=red
        if j==n:return
        for c,bits in enumerate((red,blue)):
            if any(bits&m==m for m in masks[j]):continue
            bit=1<<j
            visit(j+1,red|(bit if c==0 else 0),blue|(bit if c else 0))
    visit(1,1,0)
    return [2*x for x in totals],witness
for n,k in [(9,3),(35,4)]:
    counts,w=census(n,k)
    assert counts[n-1]>0 and counts[n]==0
    colors=''.join('R' if w[n-1]>>i&1 else 'B' for i in range(n-1))
    assert all(len({colors[j+t*d] for t in range(k)})==2 for j in range(n-1) for d in range(1,n) if j+(k-1)*d<n-1)
    print(k,counts[1:],colors)
