# sum(x) * f = sum_{i<=j} x_i x_j q_ij(x); q_ij PSD quadratic forms, q_ij(1)=0, equivariant:
# three orbit representatives (0,0),(0,1),(0,4). Then exact rational rounding.
import itertools, pickle, numpy as np, cvxpy as cp, sympy as S
from collections import defaultdict
from fractions import Fraction as F
def edge(t): return len({v//3 for v in t})==3 or len({v%3 for v in t})==3
P=list(itertools.permutations(range(3)))
G=[]
for p in P:
  for q in P:
    G.append([3*p[v//3]+q[v%3] for v in range(9)]); G.append([3*q[v%3]+p[v//3] for v in range(9)])
f=defaultdict(F)
for t in itertools.product(range(9),repeat=3): f[tuple(sorted(t))]+=F(16,243)
for t in itertools.combinations(range(9),3):
    if edge(t): f[t]-=1
tgt=defaultdict(F)
for m,c in f.items():
    for v in range(9): tgt[tuple(sorted(m+(v,)))]+=c
can=lambda m:min(tuple(sorted(g[v] for v in m)) for g in G)
reps=[(0,0),(0,1),(0,4)]
# invariant parameters: orbits of {u,v} under stabiliser of rep
par=[];lookup=[]
for k,I in enumerate(reps):
    st=[g for g in G if tuple(sorted(g[i] for i in I))==I]; L={}
    for u in range(9):
        for v in range(u,9):
            c=min(tuple(sorted((g[u],g[v]))) for g in st)
            key=(k,c)
            if key not in par: par.append(key)
            L[u,v]=L[v,u]=par.index(key)
    lookup.append(L)
n=len(par); rows=[];rhs=[]
# coefficients by monomial: full polynomial
orb=defaultdict(lambda:[F(0)]*n)
mult=[F(9),F(18),F(18)] # number of unordered pairs in orbit
tot=defaultdict(F)
for m,c in tgt.items(): tot[can(m)]+=c
for k,I in enumerate(reps):
    for u in range(9):
        for v in range(9):
            orb[can(tuple(sorted(I+(u,v))))][lookup[k][u,v]]+=mult[k]
for m in tot: rows.append(orb[m]);rhs.append(tot[m])
for k in range(3):
    for u in range(9):
        r=[F(0)]*n
        for v in range(9): r[lookup[k][u,v]]+=1
        rows.append(r);rhs.append(F(0))
print('params',n,'eqs',len(rows))
A=np.array([[float(x) for x in r] for r in rows]);b=np.array([float(x) for x in rhs])
th=cp.Variable(n);t=cp.Variable();P0=np.eye(9)-np.ones((9,9))/9
Us=np.linalg.svd(np.ones((9,9)))[0][:,1:]
def Mat(k):
    B=np.zeros((81,n))
    for (u,v),i in lookup[k].items(): B[9*u+v,i]=1
    return B
cons=[A@th==b]
for k in range(3):
    cons.append(Us.T@cp.reshape(Mat(k)@th,(9,9),order='C')@Us-t*np.eye(8)>>0)
pr=cp.Problem(cp.Maximize(t),cons);pr.solve(solver='CLARABEL');print(pr.status,t.value)
if t.value>1e-6:
    M=S.Matrix([[S.Rational(x.numerator,x.denominator) for x in r]+[S.Rational(y.numerator,y.denominator)] for r,y in zip(rows,rhs)])
    R,piv=M.rref(); free=[j for j in range(n) if j not in piv]
    for D in (6,9,12,18,27,36,54,81,108,162,243,486,972):
        x=[S.Rational(0)]*n
        for j in free: x[j]=S.Rational(round(th.value[j]*D),D)
        for i,p in enumerate(piv): x[p]=R[i,n]-sum(R[i,j]*x[j] for j in free)
        Qs=[S.Matrix(9,9,lambda u,v:x[lookup[k][u,v]]) for k in range(3)]
        mins=[min(np.linalg.eigvalsh(Us.T@np.array(Q.tolist(),float)@Us)) for Q in Qs]
        print(D,mins)
        if min(mins)>0.002:
            pickle.dump(Qs,open('Qs.pkl','wb'))
            for I,Q in zip(reps,Qs): print(I);S.pprint(Q)
            break
