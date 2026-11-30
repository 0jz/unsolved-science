#!/usr/bin/env python3
"""ARXP-30041 audit: exact (Fraction) verifier of conservation laws for periodic Toda (Flaschka variables):
a_n' = a_n (b_{n+1}-b_n), b_n' = 2(a_n^2 - a_{n-1}^2); Lax matrix L has b on diagonal, a on off-diagonals
(+ periodic corners). d/dt tr(L^k) = k tr(L^{k-1} L') must be EXACTLY 0 for integrable flow. A non-integrable
perturbation b_n' += eps*b_n^2 breaks it. N=5, 200 random rational states per k, seed fixed. Stdlib only."""
import random, json
from fractions import Fraction as F
random.seed(30041); N=5
def mat(a,b):
    L=[[F(0)]*N for _ in range(N)]
    for n in range(N):
        L[n][n]=b[n]; L[n][(n+1)%N]+=a[n]; L[(n+1)%N][n]+=a[n]
    return L
def mm(A,B): return [[sum(A[i][k]*B[k][j] for k in range(N)) for j in range(N)] for i in range(N)]
def flow(a,b,eps):
    da=[a[n]*(b[(n+1)%N]-b[n]) for n in range(N)]
    db=[2*(a[n]**2-a[n-1]**2)+eps*b[n]**2 for n in range(N)]
    return da,db
def dtrace(a,b,k,eps):
    da,db=flow(a,b,eps); L=mat(a,b); Lp=mat(da,db)
    P=[[F(int(i==j)) for j in range(N)] for i in range(N)]
    for _ in range(k-1): P=mm(P,L)
    return k*sum(mm(P,Lp)[i][i] for i in range(N))
res={}
for eps in (F(0),F(1,100)):
    row={}
    for k in (1,2,3,4,6,8):
        nz=0
        for _ in range(200):
            a=[F(random.randint(1,9),random.randint(1,5)) for _ in range(N)]
            b=[F(random.randint(-9,9),random.randint(1,5)) for _ in range(N)]
            if dtrace(a,b,k,eps)!=0: nz+=1
        row['k=%d_nonzero_of_200'%k]=nz
    res['eps=%s'%eps]=row
print(json.dumps(res,indent=1))
