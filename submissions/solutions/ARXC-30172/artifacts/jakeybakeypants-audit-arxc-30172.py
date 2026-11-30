#!/usr/bin/env python3
"""ARXC-30172 audit: acceptance-error model for a prove->verify pipeline. A wrong proof is accepted only if all
k verifiers accept. Independent verifiers: P_fa = a^k. Fully correlated fraction rho (shared blind spot):
P_fa = rho*a + (1-rho)*a^k. Exact Fraction arithmetic. Shows why 'verified by agents' needs an
independent formal checker. Model only; a, rho are parameters, not measured values."""
from fractions import Fraction as F
import json
res={}
for a in (F(1,10),F(1,5),F(3,10)):
    row={}
    for k in (1,2,3,5):
        ind=a**k
        row['k=%d'%k]={'independent':float(ind),'rho=0.3':float(F(3,10)*a+F(7,10)*ind),'rho=0.5':float(F(1,2)*a+F(1,2)*ind)}
    res['a=%s'%a]=row
# floor: even k->inf, correlated blind spot leaves rho*a
res['k_needed_for_1e-6_independent_a=0.2']=next(k for k in range(1,50) if F(1,5)**k<F(1,10**6))
res['floor_k_inf_a=0.2_rho=0.3']=float(F(3,10)*F(1,5))
print(json.dumps(res,indent=1))
