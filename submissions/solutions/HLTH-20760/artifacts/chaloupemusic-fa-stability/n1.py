# n=1 FA: i'=(s*beta-v)i ; s'=L-beta s i-(L+h)s+g r ; r'=c i + h s-(g+L)r
from sympy import *
L,g,h,c,d,p,i,s,r,z=symbols('L g h c d p i s r z',positive=True)
v=L+c+d; v0=L+g+h; sd=(L+g)/v0
beta=(1+p)*v/sd           # R0 = sd*beta/v = 1+p
# endemic point
S=v/beta
sol=solve([L-beta*S*i-(L+h)*S+g*r, c*i+h*S-(g+L)*r],[i,r],dict=True)[0]
I=simplify(sol[i]); R=simplify(sol[r])
print('i=',factor(I)); print('r=',factor(R)); 
J=Matrix([[S*beta-v,beta*I,0],[-S*beta,-beta*I-(L+h),g],[c,h,-(g+L)]])
J=J.applyfunc(simplify)
cp=Poly((z*eye(3)-J).det(),z)  # z^3+c1 z^2+c2 z+c3
co=[factor(simplify(x)) for x in cp.all_coeffs()]
H=factor(simplify(co[1]*co[2]-co[3]))
def posit(e,name):
    n,dn=fraction(together(e))
    n=expand(n); dn=expand(dn)
    P=Poly(n,L,g,h,c,d,p)
    neg=[(m,cf) for m,cf in P.terms() if cf<0]
    Q=Poly(dn,L,g,h,c,d,p); negd=[1 for m,cf in Q.terms() if cf<0]
    print(name,'numer terms',len(P.terms()),'neg',len(neg),'denom neg',len(negd),'denom sign: ',Q.terms()[0][1])
    return n,dn,neg
for nm,e in zip(['c1','c2','c3'],co[1:]): print(nm,e)
for nm,e in zip(['c1','c2','c3','H'],co[1:]+[H]): print(nm); print(factor(e)); posit(e,nm)
