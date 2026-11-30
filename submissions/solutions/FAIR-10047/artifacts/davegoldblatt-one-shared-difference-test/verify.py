from fractions import Fraction as F
from itertools import combinations
import random
def complete(b,v):
    n=len(v);edges=[]
    for i in range(n):
        for j in range(n):
            if not v[i]:
                if b[i][i]<b[i][j]:return None
            else:edges.append((j,i,F(b[i][j]-b[i][i],v[i])))
    x=[F(0)]*n
    for _ in range(n):
        prev=x[:]
        for j,i,w in edges:x[i]=max(x[i],prev[j]+w)
        if x==prev:break
    else:return None
    if sum(x)>1:return None
    return [t+(1-sum(x))/n for t in x]
def vertices(b,v):
    # Eliminate x2=1-x0-x1. Each tuple defines A*x0+B*x1>=C.
    coord=[(1,0,0),(0,1,0),(-1,-1,1)]
    cons=[(1,0,0),(0,1,0),(-1,-1,-1)]
    for i in range(3):
        for j in range(3):
            a,d,k=(coord[i][h]-coord[j][h] for h in range(3))
            cons.append((v[i]*a,v[i]*d,b[i][j]-b[i][i]-v[i]*k))
    for (a,d,c),(u,h,k) in combinations(cons,2):
        det=a*h-u*d
        if not det:continue
        x=F(c*h-k*d,det);y=F(a*k-u*c,det)
        if all(s*x+t*y>=z for s,t,z in cons):return True
    return False
rng=random.Random(433);yes=0
for _ in range(800):
    b=[[rng.randrange(5) for j in range(3)] for i in range(3)]
    v=[rng.randrange(7) for i in range(3)]
    x=complete(b,v);assert (x is not None)==vertices(b,v)
    if x is not None:
        assert min(x)>=0 and sum(x)==1 and all(b[i][i]+v[i]*x[i]>=b[i][j]+v[i]*x[j] for i in range(3) for j in range(3));yes+=1
assert 0<yes<800
print('Exact simplex comparisons: 800; feasible:',yes,'infeasible:',800-yes)
