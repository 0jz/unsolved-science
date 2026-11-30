#!/usr/bin/env python3
"""Exact solver for the (1:1) Maker-Breaker K_q clique game on K_N (Maker moves first),
for tiny N, plus the paper-style asymptotic q=log2(N) (m=b=1 gives m/log2(b+1)=1).
Shows exact small-N thresholds are computable but say nothing about the asymptotic constant."""
import json, itertools, math, sys
from functools import lru_cache
sys.setrecursionlimit(10000)
def solve(N,q):
    E=list(itertools.combinations(range(N),2)); idx={e:i for i,e in enumerate(E)}
    targets=[sum(1<<idx[e] for e in itertools.combinations(S,2)) for S in itertools.combinations(range(N),q)]
    full=(1<<len(E))-1
    @lru_cache(None)
    def win(M,B):  # Maker to move; True if Maker wins
        free=full&~(M|B)
        if not free: return False
        f=free
        while f:
            b=f&-f; f^=b
            M2=M|b
            if any(t&M2==t for t in targets): return True
            # Breaker replies; Maker must win against all
            free2=full&~(M2|B)
            if not free2: continue
            ok=True; g=free2
            while g:
                c=g&-g; g^=c
                if not win(M2,B|c): ok=False;break
            if ok: return True
        return False
    return win(0,0)
out={}
for q,Ns in ((3,[3,4,5,6]),(4,[4,5,6])):
    for N in Ns: out[f'K{q}_on_K{N}_Maker_wins']=solve(N,q)
out['log2_N_for_N=1e3,1e6,1e9']=[round(math.log2(10**k),2) for k in (3,6,9)]
out['classical_2log2N_same_N']=[round(2*math.log2(10**k),2) for k in (3,6,9)]
print(json.dumps(out,indent=1))
