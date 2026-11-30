#!/usr/bin/env python3
# Does low-rank transition structure change value-iteration iteration counts? (seeded, stdlib)
import random
def mdp(S,A,k,rng):
    # P(s'|s,a)=sum_j U[s,a,j]*V[j,s'], rank k
    V=[[rng.random() for _ in range(S)] for _ in range(k)]
    V=[[x/sum(r) for x in r] for r in V]
    P=[];R=[]
    for s in range(S):
        Ps=[];Rs=[]
        for a in range(A):
            u=[rng.random() for _ in range(k)];t=sum(u);u=[x/t for x in u]
            Ps.append([sum(u[j]*V[j][q] for j in range(k)) for q in range(S)])
            Rs.append(rng.random())
        P.append(Ps);R.append(Rs)
    return P,R
def full(S,A,rng):
    P=[];R=[]
    for s in range(S):
        Ps=[];Rs=[]
        for a in range(A):
            r=[rng.random() for _ in range(S)];t=sum(r);Ps.append([x/t for x in r]);Rs.append(rng.random())
        P.append(Ps);R.append(Rs)
    return P,R
def vi(P,R,g,tol=1e-10):
    S=len(P);v=[0.0]*S;n=0
    while True:
        n+=1;nv=[max(R[s][a]+g*sum(p*x for p,x in zip(P[s][a],v)) for a in range(len(P[s]))) for s in range(S)]
        d=max(abs(a-b) for a,b in zip(nv,v));v=nv
        if d<tol: return n
S,A=30,4
for g in (0.9,0.99):
    for name,k in (('rank1',1),('rank3',3),('full',None)):
        ns=[]
        for seed in range(10):
            rng=random.Random(seed)
            P,R=full(S,A,rng) if k is None else mdp(S,A,k,rng)
            ns.append(vi(P,R,g))
        print('gamma=%.2f %-6s VI iters mean=%.1f min=%d max=%d'%(g,name,sum(ns)/len(ns),min(ns),max(ns)))
