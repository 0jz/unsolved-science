#!/usr/bin/env python3
"""ARXP-30056 audit: exact hyper-Zagreb index HM(G)=sum_{uv in E}(d_u+d_v)^2 over ALL labelled trees on n
vertices (Pruefer enumeration, integer arithmetic). Reports min/max and extremal degree sequences for n=4..8.
Compares to closed forms: path P_n -> 4(n-3)... computed, star K_{1,n-1} -> (n-1)*n^2."""
import itertools, json
def hm_from_prufer(seq,n):
    deg=[1]*n
    for s in seq: deg[s]+=1
    d=deg[:]; edges=[]; import heapq
    leaves=[i for i in range(n) if d[i]==1]; heapq.heapify(leaves)
    for s in seq:
        l=heapq.heappop(leaves); edges.append((l,s)); d[s]-=1
        if d[s]==1: heapq.heappush(leaves,s)
    a=heapq.heappop(leaves); b=heapq.heappop(leaves); edges.append((a,b))
    return sum((deg[u]+deg[v])**2 for u,v in edges), tuple(sorted(deg,reverse=True))
res={}
for n in range(4,9):
    mn=mx=None; amn=amx=None
    for seq in itertools.product(range(n),repeat=n-2):
        h,ds=hm_from_prufer(seq,n)
        if mn is None or h<mn: mn,amn=h,ds
        if mx is None or h>mx: mx,amx=h,ds
    res[n]={'min':mn,'min_degseq':amn,'max':mx,'max_degseq':amx,'star_formula':(n-1)*n*n}
    # exact path value
    deg=[1]+[2]*(n-2)+[1]; edges=[(deg[i],deg[i+1]) for i in range(n-1)]
    res[n]['path_value']=sum((a+b)**2 for a,b in edges)
print(json.dumps(res,indent=1))
