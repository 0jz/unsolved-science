# Independent J for chain3.json: J = int L(tau) A'(tau) dtau, A' by coarea over the zero set. No cert.py code.
import sys,json

from fractions import Fraction as F
from mpmath import mp,mpf,sqrt,acos,asin,cos,sin,pi
mp.dps=40
g=[tuple(F(v) for v in k) for k in json.load(open(sys.argv[1]))]
N=int(sys.argv[2]); only=None if len(sys.argv)<4 else [int(x) for x in sys.argv[3].split(',')]
def LAp(c,d):
    a,b1,b2,e=c; da,db1,db2,de=d
    cx=-b1/(2*a); cy=-b2/(2*a); q=cx*cx+cy*cy-e/a
    if q<=0: return mpf(0),mpf(0)
    r=sqrt(q); angs=[]
    for X in (0,1):
        u=(X-cx)/r
        if -1<u<1:
            t=acos(u); angs+=[t,2*pi-t]
    for Y in (0,1):
        s=(Y-cy)/r
        if -1<s<1:
            t=asin(s); angs+=[t%(2*pi),(pi-t)%(2*pi)]
    if not angs:
        arcs=[(mpf(0),2*pi)] if 0<cx+r<1 and 0<cy<1 or (0<cx<1 and 0<cy<1) else []
        # full circle inside square only if centre-based test
        arcs=[(mpf(0),2*pi)] if (0<cx+r<1 and 0<cx-r<1 and 0<cy+r<1 and 0<cy-r<1) else []
    else:
        angs=sorted(angs); arcs=[]
        for i in range(len(angs)):
            t0=angs[i]; t1=angs[i+1] if i+1<len(angs) else angs[0]+2*pi
            tm=(t0+t1)/2; px=cx+r*cos(tm); py=cy+r*sin(tm)
            if 0<px<1 and 0<py<1: arcs.append((t0,t1))
    L=sum(r*(t1-t0) for t0,t1 in arcs)
    C0=da*(cx*cx+cy*cy+r*r)+db1*cx+db2*cy+de
    Pc=r*(2*da*cx+db1); Ps=r*(2*da*cy+db2)
    Fn=lambda t: C0*t+Pc*sin(t)-Ps*cos(t)
    Ap=-sum(Fn(t1)-Fn(t0) for t0,t1 in arcs)/(2*abs(a))
    return L,Ap
tot=mpf(0); out=[]
for k in range(len(g)-1):
    if only and k not in only: continue
    d=[g[k+1][i]-g[k][i] for i in range(4)]; d=[mpf(x.numerator)/x.denominator for x in d]
    s=mpf(0); sa=mpf(0); mxL=mpf(0)
    for j in range(N):
        w=F(2*j+1,2*N); t=3*w*w-2*w**3; tm=mpf(t.numerator)/t.denominator; wt=6*w*(1-w)
        c=[mpf(g[k][i].numerator)/g[k][i].denominator+tm*d[i] for i in range(4)]
        if c[0]==0: continue
        L,Ap=LAp(c,d); s+=L*Ap*float(wt)/N; sa+=Ap*float(wt)/N; mxL=max(mxL,L)
    print('piece',k,'J',mp.nstr(s,12),'dA',mp.nstr(sa,12),'maxL',mp.nstr(mxL,8),flush=True); tot+=s
print('TOTAL J',mp.nstr(tot,12))
