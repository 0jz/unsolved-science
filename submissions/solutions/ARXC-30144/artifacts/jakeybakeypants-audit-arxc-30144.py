#!/usr/bin/env python3
"""ARXC-30144 audit: exact (integer/Fraction) verifier for 'choose execution times C_i to maximize sum w_i C_i
subject to schedulability'. Implicit deadlines D=T, rate-monotonic fixed priority (exact response-time analysis)
vs EDF (exact: sum C/T <= 1). Exhaustive integer search on a small task set. Stdlib only, zero approximation."""
import itertools, json
from fractions import Fraction as F
T=(5,8,20,40)
def fp_ok(C):
    for i in range(len(T)):
        r=C[i]
        while True:
            n=C[i]+sum(-(-r//T[j])*C[j] for j in range(i))
            if n>T[i]: return False
            if n==r: break
            r=n
    return True
def edf_ok(C): return sum(F(c,t) for c,t in zip(C,T))<=1
def best(ok,w):
    b=None;arg=None
    for C in itertools.product(*[range(1,t+1) for t in T]):
        if ok(C):
            v=sum(wi*c for wi,c in zip(w,C))
            if b is None or v>b: b,arg=v,C
    return b,arg
res={}
for name,w in (('equal',(1,1,1,1)),('weighted_fast_first',(8,4,2,1))):
    bf=best(fp_ok,w); be=best(edf_ok,w)
    res[name]={'FP_RM':{'obj':bf[0],'C':bf[1],'U':str(sum(F(c,t) for c,t in zip(bf[1],T)))},
               'EDF':{'obj':be[0],'C':be[1],'U':str(sum(F(c,t) for c,t in zip(be[1],T)))}}
print(json.dumps(res,indent=1))
