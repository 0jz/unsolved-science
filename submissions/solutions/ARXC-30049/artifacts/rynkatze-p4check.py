# Numerical sanity check of Deniskin-Benzi Problem 4 (resolvent vs subgraph interlacing counts)
import random, math
def jacobi(A):
    n=len(A); A=[r[:] for r in A]; V=[[float(i==j) for j in range(n)] for i in range(n)]
    for sweep in range(100):
        off=sum(A[i][j]**2 for i in range(n) for j in range(n) if i!=j)
        if off<1e-22: break
        for p in range(n):
            for q in range(p+1,n):
                if abs(A[p][q])<1e-300: continue
                th=(A[q][q]-A[p][p])/(2*A[p][q]); t=(1 if th>=0 else -1)/(abs(th)+math.sqrt(th*th+1))
                c=1/math.sqrt(t*t+1); s=t*c
                for k in range(n):
                    akp,akq=A[k][p],A[k][q]; A[k][p]=c*akp-s*akq; A[k][q]=s*akp+c*akq
                for k in range(n):
                    apk,aqk=A[p][k],A[q][k]; A[p][k]=c*apk-s*aqk; A[q][k]=s*apk+c*aqk
                for k in range(n):
                    vkp,vkq=V[k][p],V[k][q]; V[k][p]=c*vkp-s*vkq; V[k][q]=s*vkp+c*vkq
    return [A[i][i] for i in range(n)],V
def sc_count(lam,c,bmax=40,N=4000):
    vals=[sum(ck*math.exp(l*b - lam_max*b) for l,ck in zip(lam,c)) for b in [bmax*(k+1)/N for k in range(N)] for lam_max in [max(lam)]]
    return changes(vals)
def changes(v,tol=1e-13):
    s=[x for x in v if abs(x)>tol]; return sum(1 for a,b in zip(s,s[1:]) if a*b<0)
def rc_count(lam,c,N=4000):
    rho=max(lam); vals=[]
    for k in range(1,N):
        t=(1/rho)*k/N
        vals.append(sum(ck/(1-t*l) for l,ck in zip(lam,c))*(1-t*rho))
    return changes(vals)
random.seed(1); worst=0; tested=0; stats={}
for trial in range(400):
    n=random.randint(7,11); p=random.uniform(0.2,0.6)
    A=[[0.0]*n for _ in range(n)]
    for i in range(n):
        for j in range(i+1,n):
            if random.random()<p: A[i][j]=A[j][i]=1.0
    lam,V=jacobi(A)
    if max(lam)<0.5: continue
    for i in range(n):
        for j in range(i+1,n):
            c=[V[i][k]**2-V[j][k]**2 for k in range(n)]
            if max(abs(x) for x in c)<1e-6: continue
            r=rc_count(lam,c,800); s=sc_count(lam,c,40,800); tested+=1
            stats[(r,s)]=stats.get((r,s),0)+1
            if r>s: print('VIOLATION?',n,A,i,j,r,s)
print(tested,sorted(stats.items()))
