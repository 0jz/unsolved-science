#!/usr/bin/env python3
# Numerical-feedback expression search: how many distinct small expressions match a target within tol
# although they are not provably equal? Target: zeta(2)=pi^2/6 numeric value; leaves {1,2,3,pi}.
import math, itertools
target=math.pi**2/6
leaves={'1':1.0,'2':2.0,'3':3.0,'pi':math.pi}
levels={1:dict((k,v) for k,v in leaves.items())}
def comb(a,b):
    out={}
    for (ea,va),(eb,vb) in itertools.product(a.items(),b.items()):
        out['(%s+%s)'%(ea,eb)]=va+vb; out['(%s-%s)'%(ea,eb)]=va-vb
        out['(%s*%s)'%(ea,eb)]=va*vb
        if vb!=0: out['(%s/%s)'%(ea,eb)]=va/vb
        if va>0 and abs(vb)<=4: out['(%s^%s)'%(ea,eb)]=va**vb
    return out
for n in range(2,5):
    cur={}
    for i in range(1,n):
        cur.update(comb(levels[i],levels[n-i]))
    levels[n]=cur
allx={}
for n in levels: allx.update(levels[n])
print('expressions (size<=4 leaves):',len(allx))
for tol in (1e-1,1e-2,1e-3,1e-4,1e-6):
    hits=[e for e,v in allx.items() if abs(v-target)<tol]
    print('tol=%g matches=%d'%(tol,len(hits)))
best=sorted(allx.items(),key=lambda kv:abs(kv[1]-target))[:3]
for e,v in best: print('closest %s = %.12f err=%.3e'%(e,v,abs(v-target)))
for tol in (1e-2,1e-3,1e-6):
    vals=set(round(v,9) for v in allx.values() if abs(v-target)<tol)
    print('tol=%g distinct numeric values=%d'%(tol,len(vals)))
