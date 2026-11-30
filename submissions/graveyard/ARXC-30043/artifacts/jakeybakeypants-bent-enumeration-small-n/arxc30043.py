# Exhaustive bentness test of f_{a,b}(x)=Tr_1^n(a x^(2^m-1)) + Tr_1^2(b x^((2^n-1)/3)), n=2m, m even, over GF(2^n).
import random, sys
POLY={4:0x13,8:0x11d,12:0x1053}
def run(n,sample=None):
    q=1<<n; P=POLY[n]
    exp=[0]*(2*q); log=[0]*q; x=1
    for i in range(q-1):
        exp[i]=x; log[x]=i; x<<=1
        if x&q: x^=P
    assert x==1 and len(set(exp[:q-1]))==q-1, 'poly not primitive'
    for i in range(q-1,2*q): exp[i]=exp[i-(q-1)]
    def mul(u,v): return 0 if u==0 or v==0 else exp[log[u]+log[v]]
    def tr(u):
        s=0; y=u
        for _ in range(n): s^=y; y=mul(y,y)
        assert s in (0,1); return s
    m=n//2; e1=(1<<m)-1; e2=(q-1)//3
    w=exp[e2]   # primitive cube root of unity omega -> F4={0,1,w,w^2}
    F4=[1,w,mul(w,w)]
    TR=[tr(u) for u in range(q)]
    pw1=[0]+[exp[(log[x]*e1)%(q-1)] for x in range(1,q)]
    pw2=[0]+[exp[(log[x]*e2)%(q-1)] for x in range(1,q)]
    def tr2(z): return z^mul(z,z)  # in F4 this is 0 or 1
    pairs=[(a,b) for a in range(1,q) for b in F4]
    if sample: random.seed(10043); pairs=random.sample(pairs,sample)
    bent=0; res=[]
    for a,b in pairs:
        # truth table indexed by x (field element as bit vector); Walsh via FWHT (bit-vector basis)
        t=[0]*q
        for x in range(1,q):
            t[x]=TR[mul(a,pw1[x])]^ (tr2(mul(b,pw2[x])) &1)
        v=[1-2*c for c in t]; h=1
        while h<q:
            for i in range(0,q,h*2):
                for j in range(i,i+h):
                    p,r=v[j],v[j+h]; v[j]=p+r; v[j+h]=p-r
            h*=2
        ok=all(abs(c)==(1<<m) for c in v)
        bent+=ok
    return len(pairs),bent
for n,s in ((4,None),(8,None),(12,200)):
    tot,b=run(n,s); print('n=%d m=%d %s: tested %d (a,b) pairs, bent %d (%.1f%%)'%(n,n//2,'exhaustive' if s is None else 'random sample',tot,b,100*b/tot))
