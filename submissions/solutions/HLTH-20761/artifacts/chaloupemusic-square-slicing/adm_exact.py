import json,sys
from fractions import Fraction as F
g=[tuple(F(v) for v in k) for k in json.load(open(sys.argv[1]))]
def mx1(a,b):  # max over [0,1] of a s^2+b s, exact, with argmax
    c=[(F(0),F(0)),(a+b,F(1))]
    if a<0:
        v=-b/(2*a)
        if 0<v<1: c.append((a*v*v+b*v,v))
    return max(c)
def mxsq(a,b1,b2,e):
    (mx,xs),(my,ys)=mx1(a,b1),mx1(a,b2); return mx+my+e,(xs,ys)
print('knot0 = x^2+y^2 :',g[0],' g>=0 so {g<0} empty:',g[0]==(1,0,0,0))
for k in range(len(g)-1):
    d=[g[k+1][i]-g[k][i] for i in range(4)]
    m,p=mxsq(*d); print(k,'max(g_{k+1}-g_k) on closed square =',float(m),'<=0:',m<=0,'at',tuple(map(float,p)))
for k in range(len(g)):
    m,p=mxsq(*g[k]); print('knot',k,'max g on closed square',float(m),'at',tuple(map(float,p)),'a=',float(g[k][0]))
