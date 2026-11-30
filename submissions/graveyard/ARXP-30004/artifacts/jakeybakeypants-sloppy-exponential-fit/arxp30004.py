# Parameter identifiability of a 2-exponential model y = A1 exp(-k1 t) + A2 exp(-k2 t): eigenvalues of J^T J at the truth.
import math
th=[1.0,1.0,0.5,0.3]   # A1,k1,A2,k2 (illustrative)
ts=[0.25*i for i in range(41)]  # 0..10, 41 points
def f(p,t): return p[0]*math.exp(-p[1]*t)+p[2]*math.exp(-p[3]*t)
def J():
    rows=[]
    for t in ts:
        r=[]
        for j in range(4):
            h=1e-6*th[j]; a=th[:]; b=th[:]; a[j]+=h; b[j]-=h
            r.append((f(a,t)-f(b,t))/(2*h)*th[j])   # log-parameter sensitivities
        rows.append(r)
    return rows
Jm=J(); M=[[sum(r[i]*r[j] for r in Jm) for j in range(4)] for i in range(4)]
def jacobi(M,it=100):
    n=len(M); A=[r[:] for r in M]
    for _ in range(it):
        p,q=max(((i,j) for i in range(n) for j in range(i+1,n)),key=lambda ij:abs(A[ij[0]][ij[1]]))
        if abs(A[p][q])<1e-14: break
        th_=0.5*math.atan2(2*A[p][q],A[q][q]-A[p][p]); c,s=math.cos(th_),math.sin(th_)
        for k in range(n):
            a,b=A[k][p],A[k][q]; A[k][p]=c*a-s*b; A[k][q]=s*a+c*b
        for k in range(n):
            a,b=A[p][k],A[q][k]; A[p][k]=c*a-s*b; A[q][k]=s*a+c*b
    return sorted(A[i][i] for i in range(n))
ev=jacobi(M)
print('eigenvalues of J^T J (log-params):',['%.3e'%e for e in ev])
print('condition number = %.3e'%(ev[-1]/ev[0]))
for sig in (0.01,0.05):
    print('noise sd=%.2f: 1-sigma log-param uncertainty along weakest direction = %.2f (factor %.1fx)'%(sig,sig/math.sqrt(ev[0]),math.exp(sig/math.sqrt(ev[0]))))
