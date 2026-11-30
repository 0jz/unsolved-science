#!/usr/bin/env python3
# Exact min bisection (brute force, n=16) vs single-start greedy swap local search on G(n,p).
import random, itertools
n=16
def cut(adj,S):
    return sum(1 for i in range(n) for j in adj[i] if i<j and ((i in S)!=(j in S)))
def exact(adj):
    best=10**9
    for c in itertools.combinations(range(1,n),n//2-1):
        S=set((0,)+c); v=cut(adj,S)
        if v<best: best=v
    return best
def local(adj,rng):
    S=set(rng.sample(range(n),n//2));cur=cut(adj,S)
    while True:
        imp=False
        for a in list(S):
            for b in [x for x in range(n) if x not in S]:
                T=(S-{a})|{b};v=cut(adj,T)
                if v<cur: S,cur,imp=T,v,True;break
            if imp:break
        if not imp:return cur
for p in (0.2,0.4):
    rng=random.Random(11);gaps=[];opt=0;N=25
    for _ in range(N):
        adj=[set() for _ in range(n)]
        for i in range(n):
            for j in range(i+1,n):
                if rng.random()<p: adj[i].add(j);adj[j].add(i)
        e=exact(adj);l=local(adj,rng);gaps.append(l-e);opt+=(l==e)
    print('p=%.1f instances=%d local==optimal in %d, mean excess cut=%.2f, max excess=%d'%(p,N,opt,sum(gaps)/N,max(gaps)))
