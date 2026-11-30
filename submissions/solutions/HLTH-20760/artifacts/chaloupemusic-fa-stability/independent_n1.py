import os
# Own derivation, n=1 FA SIRS with extra deaths. Written from the LaTeX, not from the delivery code.
import json, sys
from sympy import symbols, Matrix, QQ, ring, field
from sympy.polys.fields import field as ffield
K,L,g,h,c,d,p=ffield("L,g,h,c,d,p",QQ)
v=L+c+d; v0=L+g+h; sd=(L+g)/v0
beta=(1+p)*v/sd
# unknowns (i,s,r); equations i'=0 -> s=v/beta; solve s',r' for i,r by Cramer
s=v/beta
# s' : L - beta s i -(L+h)s + g r =0 ; r': c i + h s -(g+L) r =0
a,b,e1 = -beta*s, g, -(L-(L+h)*s)   # a i + b r = e1'
# rewrite: -beta s i + g r = -L+(L+h)s ; c i -(g+L) r = -h s
A=[[-beta*s,g],[c,-(g+L)]]; rhs=[-L+(L+h)*s,-h*s]
det=A[0][0]*A[1][1]-A[0][1]*A[1][0]
I=(rhs[0]*A[1][1]-A[0][1]*rhs[1])/det
R=(A[0][0]*rhs[1]-rhs[0]*A[1][0])/det
assert L-beta*s*I-(L+h)*s+g*R==0 and c*I+h*s-(g+L)*R==0
# Jacobian of (i,s,r) of i'=(s beta -v) i, s'=L-beta s i-(L+h)s+g r, r'=c i+h s-(g+L) r
J=[[s*beta-v,beta*I,0],[-beta*s,-beta*I-(L+h),g],[c,h,-(g+L)]]
# charpoly coefficients z^3+c1 z^2+c2 z+c3 : c1=-tr, c2=sum 2x2 principal minors, c3=-det
def m2(i,j): return J[i][i]*J[j][j]-J[i][j]*J[j][i]
tr=J[0][0]+J[1][1]+J[2][2]
c1=-tr; c2=m2(0,1)+m2(0,2)+m2(1,2)
dt=(J[0][0]*(J[1][1]*J[2][2]-J[1][2]*J[2][1])-J[0][1]*(J[1][0]*J[2][2]-J[1][2]*J[2][0])+J[0][2]*(J[1][0]*J[2][1]-J[1][1]*J[2][0]))
c3=-dt
H=c1*c2-c3
out={}
for nm,e in [('c1',c1),('c2',c2),('c3',c3),('H',H)]:
    n,dn=e.numer,e.denom
    nt=list(n.terms()); dt_=list(dn.terms())
    print(nm,'num terms',len(nt),'neg',sum(1 for m,cf in nt if cf<0),'den terms',len(dt_),'neg',sum(1 for m,cf in dt_ if cf<0), 'den lead', dt_[0][1],'num lead',nt[0][1])
    out[nm]=(nt,dt_)
# compare with certificate by cross multiplication
cert=json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'cert_n1.json')))
R_,*_=ring("L,g,h,c,d,p",QQ)
def topoly(terms):
    return sum((R_.from_dict({tuple(m):QQ(cf)}) for m,cf in terms),R_.zero)
for nm in ['c1','c2','c3','H']:
    cn=topoly(cert['poly'][nm]['num']); cd=topoly(cert['poly'][nm]['den'])
    mn=topoly([(m,int(cf)) for m,cf in out[nm][0]]); md=topoly([(m,int(cf)) for m,cf in out[nm][1]])
    print(nm,'cross-mult equal:', mn*cd==cn*md, ' same up to sign/scalar numerators equal:',mn==cn, md==cd)
