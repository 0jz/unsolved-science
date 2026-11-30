# Independent check of the positivity certificates. No sympy: json + Fractions.
# (1) every coefficient of every numerator/denominator is a positive integer (=> value > 0 on the open orthant);
# (2) at random exact rational points, numerator/denominator equals the Hurwitz quantity computed straight from
#     the Jacobian at the endemic point (endemic point solved by linear algebra for n=1, explicit formulas for n=2,
#     itself checked to be a fixed point).
import hashlib, json, os, random, sys
from fractions import Fraction as F
random.seed(11)
def ev(terms,pt):
    tot=F(0)
    for m,cf in terms:
        t=F(cf)
        for v,e in zip(pt,m):
            if e: t*=v**e
        tot+=t
    return tot
def charpoly(J):
    n=len(J); Mk=[[0]*n for _ in range(n)]; c=[F(1)]
    for k in range(1,n+1):
        Mk=[[sum(J[i][l]*Mk[l][j] for l in range(n))+(c[k-1] if i==j else 0) for j in range(n)] for i in range(n)]
        AM=[[sum(J[i][l]*Mk[l][j] for l in range(n)) for j in range(n)] for i in range(n)]
        c.append(-sum(AM[i][i] for i in range(n))/k)
    return c
def rnd(): return F(random.randint(1,40),random.randint(1,40))
def n1(pt):
    L,g,h,c,d,p=pt
    v=L+c+d; v0=L+g+h; sd=(L+g)/v0; beta=(1+p)*v/sd; S=v/beta
    # i,r from linear equations: L-beta S i-(L+h)S+g r=0 ; c i+hS-(g+L) r=0
    a11,a12,b1=beta*S,-g,L-(L+h)*S   # beta S i - g r = b1 ... (sign) 
    # beta S i - g r = L-(L+h)S ; c i -(g+L) r = -h S
    det=beta*S*(-(g+L))-(-g)*c
    I=((L-(L+h)*S)*(-(g+L))-(-g)*(-h*S))/det
    R=(beta*S*(-h*S)-c*(L-(L+h)*S))/det
    assert L-beta*S*I-(L+h)*S+g*R==0 and c*I+h*S-(g+L)*R==0 and I>0 and R>0
    J=[[S*beta-v,beta*I,0],[-S*beta,-beta*I-(L+h),g],[c,h,-(g+L)]]
    cp=charpoly(J); c1,c2,c3=cp[1:]
    return dict(c1=c1,c2=c2,c3=c3,H=c1*c2-c3)
def n2(pt,names):
    P=dict(zip(names,pt)); L,g,h,ei,er,c,x,y,p=[P[k] for k in 'L g h ei er c x y p'.split()]; d=P.get('d',F(0))
    v0=L+g+h; v1=L+ei+er; v2=L+c+d; sd=(L+g)/v0; R0=1+p
    T=R0*v0*v1*v2/(L+g); be=x*T/((x+y)*v2); bi=y*T/((x+y)*ei)
    assert sd*(be/v1+bi*ei/(v1*v2))==R0
    v3=(v1+g)*v2+g*ei; K=L*(L+g)/(L*v3+g*d*ei)*(1-1/R0)
    E=K*v2; I=K*ei; S=sd/R0; R=(h*S+er*E+c*I)/(g+L)
    assert (be*S-v1)*E+bi*S*I==0 and ei*E-v2*I==0 and L-S*(be*E+bi*I)-(L+h)*S+g*R==0 and er*E+c*I+h*S-(g+L)*R==0
    J=[[be*S-v1,bi*S,be*E+bi*I,0],[ei,-v2,0,0],[-be*S,-bi*S,-(L+h)-be*E-bi*I,g],[er,c,h,-(L+g)]]
    a1,a2,a3,a4=charpoly(J)[1:]; H2=a1*a2-a3
    return dict(a1=a1,a2=a2,a3=a3,a4=a4,H2=H2,H3=a3*H2-a1*a1*a4)
def load(fn):
    """Load a certificate; reassemble numerators split into parts and check the recorded sha256 of the original."""
    C = json.load(open(fn))
    want = C.pop("sha256_of_canonical_full_certificate", None)
    for v in C["poly"].values():
        for part in v.pop("num_parts", []):
            v["num"].extend(json.load(open(os.path.join(os.path.dirname(os.path.abspath(fn)), part))))
    if want is not None:
        got = hashlib.sha256(json.dumps(C, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
        assert got == want, ("reassembled certificate differs from the original", got)
        print(" reassembled certificate matches sha256", want)
    return C
for fn in sys.argv[1:]:
    C=load(fn); names=C['vars']; print(fn,C['meta'])
    for k,v in C['poly'].items():
        assert all(cf>0 for _,cf in v['num']) and all(cf>0 for _,cf in v['den']), k
        assert all(len(m)==len(names) for m,_ in v['num']+v['den'])
    N=int(sys.argv[0] and 40)
    for _ in range(N):
        pt=[rnd() for _ in names]
        ref=n1(pt) if 'n1' in fn else n2(pt,names)
        for k,v in C['poly'].items():
            assert ev(v['num'],pt)/ev(v['den'],pt)==ref[k],(fn,k)
    print(' ok: all coefficients positive integers; %d exact points match the direct Jacobian computation'%N)
