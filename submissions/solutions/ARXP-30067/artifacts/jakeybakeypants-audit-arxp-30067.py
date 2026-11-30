#!/usr/bin/env python3
"""Finite-size zero-T Ising (Glauber, random sequential) after a Bernoulli quench.
Reports, for 1D ring (N=2000) and 2D torus (L=48), the fraction of spins that flip
in each decade of time (sweeps). A finite lattice is always eventually frozen or
trapped, so this cannot decide the infinite-volume question -- it only quantifies it."""
import json, random
def run(dim, size, sweeps, seed):
    rnd=random.Random(seed)
    if dim==1:
        N=size; nb=lambda i:[(i-1)%N,(i+1)%N]
    else:
        L=size; N=L*L
        nb=lambda i:[((i//L-1)%L)*L+i%L,((i//L+1)%L)*L+i%L,(i//L)*L+(i-1)%L if False else (i//L)*L+(i%L-1)%L,(i//L)*L+(i%L+1)%L]
    nbrs=[nb(i) for i in range(N)]
    s=[rnd.choice((-1,1)) for _ in range(N)]
    marks=[1,10,100,1000]; flips_in=[set() for _ in marks]; total=0
    for t in range(1,sweeps+1):
        for _ in range(N):
            i=rnd.randrange(N)
            h=sum(s[j] for j in nbrs[i])
            if h*s[i]<0 or (h==0 and rnd.random()<0.5):
                if h!=0 or True:
                    s[i]=-s[i]
                    for k,m in enumerate(marks):
                        if t>m/10 and t<=m: flips_in[k].add(i)
    return {f'sweeps_({m/10:g},{m}]':round(len(f)/N,4) for m,f in zip(marks,flips_in)}
out={'1D_N2000':run(1,2000,1000,1),'2D_L48':run(2,48,1000,1)}
print(json.dumps(out,indent=1))
