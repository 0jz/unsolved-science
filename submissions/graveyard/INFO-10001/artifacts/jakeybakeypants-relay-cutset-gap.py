import math
# Gaussian relay channel (source->relay d1, relay->dest d2, source->dest 1), path loss exponent 2.
# Compare cut-set upper bound with decode-forward (DF) and direct-link rates. P=10 (linear SNR units).
def C(x): return 0.5*math.log2(1+x)
P=10.0
worst=(0,None)
for i in range(1,100):
    d1=i/100; d2=1-d1
    g1,g2,g3=1/d1**2,1/d2**2,1.0
    cut=min(C(P*(g1+g3)), C(P*g3)*0+0.5*math.log2(1+P*(g2+g3+2*math.sqrt(g2*g3))) if False else 0)
    # cut-set: min( C((g1+g3)P*(1-r^2)) , C((g3+g2+2r sqrt(g2 g3))P) ) maximised over correlation r
    best=0
    for k in range(0,1001):
        r=k/1000
        a=C(P*(g1+0)*(1-r*r)+P*g3*(1-r*r)) if False else C(P*(g1+g3)*(1-r*r))
        b=C(P*(g3+g2+2*r*math.sqrt(g2*g3)))
        best=max(best,min(a,b))
    df=0
    for k in range(0,1001):
        r=k/1000
        df=max(df,min(C(P*g1*(1-r*r)),C(P*(g3+g2+2*r*math.sqrt(g2*g3)))))
    direct=C(P*g3)
    ach=max(df,direct)
    gap=best-ach
    if gap>worst[0]: worst=(gap,(d1,best,df,direct))
    if i%10==0: print(f'd1={d1:.2f} cutset={best:.4f} DF={df:.4f} direct={direct:.4f} gap={gap:.4f}')
print('max gap bits/use: %.4f at d1=%.2f (cutset %.4f, DF %.4f, direct %.4f)'%(worst[0],*worst[1]))
