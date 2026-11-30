# Certified upper bound on J = int L dA for the chain of generalised discs g_tau = (1-tau) g_k + tau g_{k+1},
# g = a|x|^2+b.x+e, Omega = {g<0} ∩ [0,1]^2.  Knots exact rationals; nesting checked in exact Fraction arithmetic;
# L, A by ball arithmetic (python-flint) with every case distinction decided by certified ball comparisons
# (on an undecided interval we subdivide; at depth limit we use L<=4 -- the boundary of a convex set D∩V has length <=4).
import sys,os
from fractions import Fraction as Fr
from flint import arb, fmpq, ctx
import json, math
ctx.prec=200
pi=arb.pi()
class Undec(Exception): pass
def Aq(q): q=Fr(q); return arb(fmpq(q.numerator,q.denominator))
def ball(p,q):
    m=(Fr(p)+Fr(q))/2; return arb(Aq(m),Aq((Fr(q)-Fr(p))/2).upper())
def pos(x):
    if x>0: return True
    if x<0: return False
    raise Undec()
def cmp_lt(x,y):  # certified x<y or y<x
    if x.upper()<y.lower(): return True
    if y.upper()<x.lower(): return False
    raise Undec(('cmp',x.str(8),y.str(8)))
def Gf(u,r):  # antiderivative of sqrt(r^2-u^2) for true |u|<=r; enclosures clamped to the true domain
    w=u/r
    lo=w.lower(); hi=w.upper()
    if lo<=-1: alo=-pi/2
    elif lo>=1: alo=pi/2
    else: alo=lo.asin()
    if hi>=1: ahi=pi/2
    elif hi<=-1: ahi=-pi/2
    else: ahi=hi.asin()
    lo_=alo.lower(); hi_=ahi.upper()
    wc=arb((lo_+hi_)/2,((hi_-lo_)/2).upper())     # enclosure of asin over the clamped range
    asn=wc
    rad=r*r-u*u
    if rad.lower()<=0:
        up=rad.upper()
        sq=arb(0) if up<=0 else arb(0,1)*arb(up).sqrt().upper()
    else: sq=rad.sqrt()
    return (u*sq+r*r*asn)/2
def LA_ball(a,b1,b2,e):
    if a>0: sgn=1
    elif a<0: sgn=-1
    else: raise Undec()
    cx=-b1/(2*a); cy=-b2/(2*a); q=cx*cx+cy*cy-e/a
    if q>0: pass
    elif q<0: return arb(0),(arb(0) if sgn>0 else arb(1))
    else: raise Undec()
    r=q.sqrt()
    angs=[]; xsb=[arb(0),arb(1)]; skipext=False
    for X in (0,1):
        u=(X-cx)/r
        if abs(u)<1 if False else (u.upper()<1 and u.lower()>-1):
            t=u.acos(); angs+= [t,2*pi-t]
        elif u.lower()>1 or u.upper()<-1: pass
        else: raise Undec()
    for Y in (0,1):
        s=(Y-cy)/r
        if s.upper()<1 and s.lower()>-1:
            t=s.asin()
            if s.upper()==0 and s.lower()==0: angs+=[arb(0),pi]; skipext=True
            elif s>0: angs+=[t,pi-t]
            elif s<0: angs+=[2*pi+t,pi-t]
            else: raise Undec()
            w=(r*r-(Y-cy)**2).sqrt() if not (s.upper()==0 and s.lower()==0) else r
            for x in (cx-w,cx+w):
                if x.lower()>0 and x.upper()<1: xsb.append(x)
                elif x.upper()<0 or x.lower()>1: pass
                else: raise Undec()
        elif s.lower()>1 or s.upper()<-1: pass
        else: raise Undec()
    for x in (() if skipext else (cx-r,cx+r)):
        if x.lower()>0 and x.upper()<1: xsb.append(x)
        elif x.upper()<0 or x.lower()>1: pass
        else: raise Undec()
    def clusters(lst):
        # sort by midpoint, merge transitively overlapping balls -> list of (lo,hi) exact arb bounds
        lst=sorted(lst,key=lambda b: float(b.mid()))
        out=[]
        for b in lst:
            lo,hi=b.lower(),b.upper()
            if out and out[-1][1]>=lo:
                out[-1]=(out[-1][0],hi if hi>out[-1][1] else out[-1][1])
            else: out.append((lo,hi))
        return out
    def inside(t):
        px=cx+r*t.cos(); py=cy+r*t.sin()
        if px>0 and px<1 and py>0 and py<1: return True
        if px<0 or px>1 or py<0 or py>1: return False
        raise Undec('inside')
    L=arb(0)
    if not angs:
        if inside(arb(0)): L=2*pi*r
    else:
        cl=clusters(angs)
        for lo,hi in cl:
            if hi>lo: L+=arb(r.upper()*(hi-lo)/2,(r.upper()*(hi-lo)/2).upper())   # sliver: [0, r*width]
        pts=[(cl[k][1],cl[k+1][0]) for k in range(len(cl)-1)]+[(cl[-1][1],cl[0][0]+2*pi)]
        for t0,t1 in pts:
            if t1>t0 and inside((t0+t1)/2): L+=r*(t1-t0)
    A=arb(0); cl=clusters(xsb)
    for lo,hi in cl:
        if hi>lo: A+=arb((hi-lo)/2,((hi-lo)/2).upper())      # sliver: area in [0, width]
    for k in range(len(cl)-1):
        xa,xb=cl[k][1],cl[k+1][0]
        if not xb>xa: continue
        xm=(xa+xb)/2; du=xm-cx
        if (abs(du).lower()>r.upper()): continue
        if not (abs(du).upper()<r.lower()): raise Undec('du')
        S=(r*r-du*du).sqrt(); hi=cy+S; lo=cy-S; w=xb-xa
        dG=Gf(xb-cx,r)-Gf(xa-cx,r)
        if hi>1: Ah=w
        elif hi<0: Ah=arb(0)
        elif hi>0 and hi<1: Ah=cy*w+dG
        else: raise Undec('hi')
        if lo<0: Al=arb(0)
        elif lo>1: Al=w
        elif lo>0 and lo<1: Al=cy*w-dG
        else: raise Undec('lo')
        A+=Ah-Al
    return L,(A if sgn>0 else 1-A)
def coef(gk,gk1,tau):  # tau arb
    return [Aq(gk[i])+tau*(Aq(gk1[i])-Aq(gk[i])) for i in range(4)]
def point(gk,gk1,t):
    t=Fr(t)
    if t==0 and gk[0]==1 and gk[1]==0 and gk[2]==0 and gk[3]==0: return arb(0),arb(0)
    return LA_ball(*coef(gk,gk1,Aq(t)))
def maxV(da,db1,db2):
    m=Fr(0)
    for db in (db1,db2):
        c=[Fr(0),da+db]
        if da<0:
            v=-db/(2*da)
            if 0<v<1: c.append(da*v*v+db*v)
        m+=max(c)
    return m
def check_chain(g):
    assert g[0]==(1,0,0,0)
    for k in range(len(g)-1):
        D=[g[k+1][i]-g[k][i] for i in range(4)]
        assert maxV(D[0],D[1],D[2])+D[3]<=0, ("not nested",k)
    a,b1,b2,e=g[-1]; assert maxV(a,b1,b2)+e<0, "last not covering"
def certify(g,tol=Fr(1,2000),dmax=44,verbose=True,only=None):
    check_chain(g)
    Jup=arb(0); Atot=arb(0); fb=[0,Fr(0)]
    def seg(k,t0,t1,d):
        nonlocal Jup,Atot
        try:
            Ls,_=LA_ball(*coef(g[k],g[k+1],ball(t0,t1))) if not (t0==0 and k==0) else (None,None)
            if Ls is None: raise Undec()
            Lu=Ls.upper()
            ok=(Ls.rad()<Aq(tol)) or d>=dmax
        except Undec:
            Lu=None; ok=False
        if not ok or Lu is None:
            if d<dmax:
                m=(t0+t1)/2; seg(k,t0,m,d+1); seg(k,m,t1,d+1); return
            Lu=arb(4)
        A0=point(g[k],g[k+1],t0)[1]; A1=point(g[k],g[k+1],t1)[1]
        dA=(A1.upper()-A0.lower())
        if dA<0: dA=arb(0)
        Jup+=Lu*dA
        if d>=dmax: fb[0]+=1; fb[1]+=t1-t0
    for k in (range(len(g)-1) if only is None else [only]):
        seg(k,Fr(0),Fr(1),0)
        if verbose: print('piece',k,'done  Jup so far',Jup.upper().str(8),flush=True)
    Aend=point(g[-2],g[-1],Fr(1))[1]
    if only is not None:
        A0=point(g[only],g[only+1],Fr(0))[1];A1=point(g[only],g[only+1],Fr(1))[1]
        print('PIECE',only,'Jup',Jup.upper().str(12),'A0',A0.mid().str(12),'A1',A1.mid().str(12),'fallback',fb[0],float(fb[1]),flush=True); return Jup,A1
    if verbose: print("Jup <=",Jup.upper().str(12),"  A(end)=",Aend.str(15),"  fallback segs",fb[0],"len",float(fb[1]))
    return Jup,Aend
