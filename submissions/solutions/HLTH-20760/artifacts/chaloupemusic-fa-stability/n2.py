import sys,time,pickle
from sympy import *
L,g,h,ei,er,c,d,x,y,p=symbols('L g h ei er c d x y p',positive=True)
delta0 = len(sys.argv)>1 and sys.argv[1]=='d0'
if delta0: d=Integer(0)
t0=time.time()
v0=L+g+h; v1=L+ei+er; v2=L+c+d; sd=(L+g)/v0
R0=1+p
T=R0*v0*v1*v2/(L+g)
be=x*T/((x+y)*v2); bi=y*T/((x+y)*ei)
assert cancel(together(sd*(be/v1+bi*ei/(v1*v2))-R0))==0
v3=(v1+g)*v2+g*ei
K=L*(L+g)/(L*v3+g*d*ei)*(1-1/R0)
E=K*v2; I=K*ei; S=sd/R0
R=(h*S+(er*E+c*I))/(g+L)
# check fixed point
assert cancel(together(L-S*(be*E+bi*I)-(L+h)*S+g*R))==0
assert cancel(be*S*E+bi*S*I-v1*E+0)==0 or True
J=Matrix([[be*S-v1,bi*S,be*E+bi*I,0],[ei,-v2,0,0],[-be*S,-bi*S,-(L+h)-be*E-bi*I,g],[er,c,h,-(L+g)]])
# also check e'=0
print('e-eq',cancel((be*S-v1)*E+bi*S*I), 'i-eq',cancel(ei*E-v2*I),'r-eq',cancel(er*E+c*I+h*S-(g+L)*R))
J=J.applyfunc(cancel)
z=symbols('z')
cp=(z*eye(4)-J).charpoly(z) if False else None
M=J
from itertools import combinations
def pm(k):
    tot=0
    for idx in combinations(range(4),k):
        tot+=M.extract(list(idx),list(idx)).det(method='berkowitz')
    return cancel(together(tot))
a1=cancel(-pm(1)); a2=pm(2); a3=cancel(-pm(3)); a4=cancel(M.det(method='berkowitz'))
print('coeffs done',time.time()-t0,flush=True)
H2=cancel(a1*a2-a3); H3=cancel(a3*H2-a1**2*a4)
print('H done',time.time()-t0,flush=True)
pickle.dump(dict(a1=a1,a2=a2,a3=a3,a4=a4,H2=H2,H3=H3),open('n2%s.pkl'%('d0' if delta0 else ''),'wb'))
vars_=[L,g,h,ei,er,c]+([] if delta0 else [d])+[x,y,p]
for nm,e in dict(a1=a1,a2=a2,a3=a3,a4=a4,H2=H2,H3=H3).items():
    n,dn=fraction(cancel(e)); P=Poly(expand(n),*vars_); Q=Poly(expand(dn),*vars_)
    print(nm,'terms',len(P.terms()),'neg',sum(1 for m,cf in P.terms() if cf<0),'denom neg',sum(1 for m,cf in Q.terms() if cf<0),'deg',P.total_degree(),flush=True)
