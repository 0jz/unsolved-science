#!/usr/bin/env python3
# Flat wCDM: how far does D_L(z=1) at w=-1+eps differ from LambdaCDM (w=-1)?
# Shows no exact/finite numeric check separates w=-1 from w<-1 (phantom).
import math
OM=0.3
def E(z,w): return math.sqrt(OM*(1+z)**3+(1-OM)*(1+z)**(3*(1+w)))
def dl(z,w,n=20000):
    h=z/n; s=E(0,w)**-1+E(z,w)**-1
    for i in range(1,n): s+=(4 if i%2 else 2)/E(i*h,w)
    return (1+z)*s*h/3  # in units c/H0
base=dl(1.0,-1.0)
print('D_L(z=1) LCDM [c/H0]=%.9f'%base)
for eps in (0.1,0.01,0.001,1e-4,1e-6):
    for w in (-1-eps,-1+eps):
        d=dl(1.0,w); print('w=%.7f D_L=%.9f rel_diff=%.3e'%(w,d,(d-base)/base))
# Big Rip time (flat, w<-1, Omega_m neglected): t_rip-t0 = 2/(3|1+w|sqrt(OL)) /H0
for w in (-1.1,-1.05,-1.01,-1.001):
    print('w=%.3f Big Rip in %.1f /H0'%(w,2/(3*abs(1+w)*math.sqrt(1-OM))))
