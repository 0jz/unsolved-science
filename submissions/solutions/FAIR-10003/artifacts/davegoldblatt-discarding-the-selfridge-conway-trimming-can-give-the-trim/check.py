from fractions import Fraction as F
Q=[0]
def cdf(v,y): return sum(m if y>=b else m*(y-a)/(b-a) if y>a else 0 for a,b,m in v)
def inv(v,c):
    for a,b,m in v:
        if c<=m: return a+(b-a)*c/m
        c-=m
def ev(v,x,y): Q[0]+=1; return cdf(v,y)-cdf(v,x)
def cut(v,x,r): Q[0]+=1; return inv(v,cdf(v,x)+r)
def run(d):
    Q[0]=0; o,th,tt,one=F(0),F(1,3),F(2,3),F(1)
    v1=v3=[(o,one,one)]
    v2=[(o,th,1-2*d),(th,tt,d),(tt,one,d)]
    c1=cut(v1,o,th); c2=cut(v1,c1,th)
    P=[(o,c1),(c1,c2),(c2,one)]
    w=[ev(v2,*p) for p in P]
    top=w.index(max(w)); sec=sorted(w)[1]
    t=cut(v2,P[top][0],w[top]-sec); P[top]=(t,P[top][1]); w[top]=sec
    w3=[ev(v3,*p) for p in P]; g3=w3.index(max(w3))
    rest=[k for k in range(3) if k!=g3]
    g2=top if top in rest else max(rest,key=lambda k:w[k])
    g1=[k for k in rest if k!=g2][0]
    own={1:P[g1],2:P[g2],3:P[g3]}; vals={1:v1,2:v2,3:v3}
    V=lambda i,p: cdf(vals[i],p[1])-cdf(vals[i],p[0])
    assert all(V(i,own[i])>=V(i,own[j]) for i in own for j in own)
    assert len({c1,c2,t})==3 and 0<t and Q[0]==9
    return V(2,own[2]),[3*V(i,own[i])>=1 for i in own]
for d in (F(1,10),F(1,100),F(1,1000)):
    got,prop=run(d)
    assert got==d and prop==[True,False,True]
print(run(F(1,100)))
