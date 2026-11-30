import math, random
random.seed(1)
def poly(n):
    a=sorted(random.uniform(0,2*math.pi) for _ in range(n))
    return [(math.cos(t)*(1+0.0),math.sin(t)*random.uniform(0.3,1.0)) for t in a]  # points in angular order, star-shaped ellipse-ish
def convex_hull(pts):
    pts=sorted(pts)
    def cr(o,a,b): return (a[0]-o[0])*(b[1]-o[1])-(a[1]-o[1])*(b[0]-o[0])
    lo=[];
    for p in pts:
        while len(lo)>=2 and cr(lo[-2],lo[-1],p)<=0: lo.pop()
        lo.append(p)
    up=[]
    for p in reversed(pts):
        while len(up)>=2 and cr(up[-2],up[-1],p)<=0: up.pop()
        up.append(p)
    return lo[:-1]+up[:-1]
d=lambda a,b: math.dist(a,b)
def mwt(P):
    n=len(P); c=[[0]*n for _ in range(n)]
    for l in range(2,n):
        for i in range(n-l):
            j=i+l
            c[i][j]=min(c[i][k]+c[k][j]+d(P[i],P[k])+d(P[k],P[j])+d(P[i],P[j]) for k in range(i+1,j))
    return c[0][n-1]+d(P[0],P[n-1])  # perimeter-inclusive: internal diagonals counted via triangle sums
def cost_total(P,diags):
    n=len(P); return sum(d(P[i],P[(i+1)%n]) for i in range(n))+sum(d(P[i],P[j]) for i,j in diags)
def mwt_len(P):
    n=len(P); f={}
    def g(i,j):
        if j-i<2: return 0.0
        if (i,j) in f: return f[(i,j)]
        v=min(g(i,k)+g(k,j)+(d(P[i],P[k]) if k-i>1 else 0)+(d(P[k],P[j]) if j-k>1 else 0) for k in range(i+1,j))
        f[(i,j)]=v; return v
    import sys; sys.setrecursionlimit(10000)
    n=len(P); return g(0,n-1)+sum(d(P[i],P[(i+1)%n]) for i in range(n))
def greedy(P):
    n=len(P)
    def cross(a,b,c,e):
        # proper crossing of chords (a,b),(c,e) by index on convex polygon
        if len({a,b,c,e})<4: return False
        a,b=min(a,b),max(a,b); return (a<c<b)!=(a<e<b)
    cand=sorted(((d(P[i],P[j]),i,j) for i in range(n) for j in range(i+2,n) if not(i==0 and j==n-1)))
    ch=[]
    for L,i,j in cand:
        if all(not cross(i,j,a,b) for a,b in ch): ch.append((i,j))
    return cost_total(P,ch)
worst=1; tot=0; N=200
for t in range(N):
    P=convex_hull([(random.random(),random.random()) for _ in range(60)])
    if len(P)<5: continue
    r=greedy(P)/mwt_len(P); tot+=r; worst=max(worst,r)
print('instances',N,'mean greedy/MWT %.6f'%(tot/N),'max %.6f'%worst)
# adversarial search: hill-climb points of a convex 12-gon to maximise greedy/MWT
best=1;bP=None
for t in range(300):
    n=12
    ang=sorted(random.uniform(0,2*math.pi) for _ in range(n))
    P=[(math.cos(a),math.sin(a)) for a in ang]
    r=greedy(P)/mwt_len(P)
    if r>best: best=r
print('random convex 12-gons max greedy/MWT %.6f'%best)
