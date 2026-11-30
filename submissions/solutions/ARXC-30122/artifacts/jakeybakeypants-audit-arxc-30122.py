import math, random, json
# f(x)=max_i |x_i-c_i|, 1-Lipschitz in l2, minimum 0 at c. Domain: unit ball radius R=1 centred at 0 (c inside).
def mk(d,seed):
    r=random.Random(seed); c=[r.uniform(-1,1) for _ in range(d)]; n=math.sqrt(sum(v*v for v in c)); c=[v/n*0.7 for v in c]
    def oracle(x):
        j=max(range(d),key=lambda i:abs(x[i]-c[i])); g=[0.0]*d; g[j]=1.0 if x[j]>=c[j] else -1.0
        return abs(x[j]-c[j]),g
    return oracle
def subgrad(d,orc,eps,cap=10**6):
    x=[0.0]*d;best=1e9
    for t in range(1,cap+1):
        v,g=orc(x);best=min(best,v)
        if best<eps: return t
        eta=1.0/math.sqrt(t); x=[xi-eta*gi for xi,gi in zip(x,g)]
        n=math.sqrt(sum(a*a for a in x)); 
        if n>1: x=[a/n for a in x]
    return None
def ellipsoid(d,orc,eps,cap=10**5):
    x=[0.0]*d; P=[[1.0 if i==j else 0.0 for j in range(d)] for i in range(d)]; best=1e9
    for t in range(1,cap+1):
        v,g=orc(x);best=min(best,v)
        if best<eps: return t
        Pg=[sum(P[i][j]*g[j] for j in range(d)) for i in range(d)]
        gPg=sum(g[i]*Pg[i] for i in range(d)); s=math.sqrt(gPg)
        b=[p/s for p in Pg]
        x=[xi-bi/(d+1) for xi,bi in zip(x,b)]
        f=d*d/(d*d-1.0)
        P=[[f*(P[i][j]-2.0/(d+1)*b[i]*b[j]) for j in range(d)] for i in range(d)]
    return None
out={'eps':0.01,'memory_floats':{}}
for d in (2,4,8):
    o=mk(d,d)
    out['d=%d'%d]={'subgradient_queries':subgrad(d,o,0.01),'ellipsoid_queries':ellipsoid(d,o,0.01),'subgradient_memory_floats':2*d,'ellipsoid_memory_floats':d*d+d}
print(json.dumps(out))
json.dump(out,open('submissions/solutions/ARXC-30122/artifacts/jakeybakeypants-audit-arxc-30122-results.json','w'),indent=1)
