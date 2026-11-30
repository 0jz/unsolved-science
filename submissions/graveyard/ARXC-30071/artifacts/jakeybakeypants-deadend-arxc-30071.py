#!/usr/bin/env python3
# Z2 synchronization: C = x x^T + sigma*W (W symmetric Gaussian, zero diag). MLE = argmax x^T C x over +-1^n.
# SDP max <C,X> s.t. diag X=1, X>>0 is tight at x_hat if Lambda - C >> 0 with Lambda=diag(C x_hat * x_hat) (dual certificate).
# We check the certificate for the brute-forced MLE; certificate => SDP tight (sufficient, exact up to PSD test tolerance).
import random, itertools, math
def min_eig(M,sweeps=60):
    n=len(M);A=[r[:] for r in M]
    for _ in range(sweeps):
        off=sum(A[i][j]**2 for i in range(n) for j in range(i+1,n))
        if off<1e-22: break
        for p in range(n):
            for q in range(p+1,n):
                if abs(A[p][q])<1e-14: continue
                th=0.5*math.atan2(2*A[p][q],A[q][q]-A[p][p]);c,s=math.cos(th),math.sin(th)
                for k in range(n):
                    a,b=A[k][p],A[k][q];A[k][p]=c*a-s*b;A[k][q]=s*a+c*b
                for k in range(n):
                    a,b=A[p][k],A[q][k];A[p][k]=c*a-s*b;A[q][k]=s*a+c*b
    return min(A[i][i] for i in range(n))
n=10
pts=[v for v in itertools.product((1,-1),repeat=n) if v[0]==1]
for sigma in (0.5,1.0,1.5,2.0,3.0):
    rng=random.Random(7);trials=60;mle_wrong=0;tight=0;tight_and_wrong=0
    for _ in range(trials):
        W=[[0.0]*n for _ in range(n)]
        for i in range(n):
            for j in range(i+1,n): W[i][j]=W[j][i]=rng.gauss(0,1)
        C=[[1+sigma*W[i][j] if i!=j else 0.0 for j in range(n)] for i in range(n)]  # truth x=all ones
        best=None;bv=-1e18
        for v in pts:
            val=sum(v[i]*C[i][j]*v[j] for i in range(n) for j in range(n))
            if val>bv: bv,best=val,v
        wrong=(best!=tuple([1]*n)); mle_wrong+=wrong
        lam=[sum(C[i][j]*best[j] for j in range(n))*best[i] for i in range(n)]
        M=[[(lam[i] if i==j else 0)-C[i][j] for j in range(n)] for i in range(n)]
        t=min_eig(M)>-1e-9; tight+=t; tight_and_wrong+=(t and wrong)
    print('sigma=%.1f trials=%d MLE!=truth: %d  certificate(tight): %d  tight while MLE wrong: %d'%(sigma,trials,mle_wrong,tight,tight_and_wrong))
