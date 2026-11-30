#!/usr/bin/env python3
# Digital-twin staleness: physical joint x(t)=A sin(2 pi f t). Twin receives samples every T with latency L.
# Compare zero-order hold (ZOH) vs linear extrapolation from the last two samples; RMS error over 10 s.
import math
A,f=1.0,2.0   # 1 rad amplitude, 2 Hz
dt=1e-4
def run(T,L,mode):
    x=lambda t:A*math.sin(2*math.pi*f*t)
    se=0.0;n=0;t=0.0
    while t<10.0:
        k=math.floor((t-L)/T)
        if k>=1:
            t1,t0=k*T,(k-1)*T
            if mode=='zoh': est=x(t1)
            else: est=x(t1)+(x(t1)-x(t0))/T*(t-L-t1+L)  # extrapolate to now
            se+=(est-x(t))**2;n+=1
        t+=dt
    return math.sqrt(se/n)
print('signal RMS = %.4f'%(A/math.sqrt(2)))
for T,L in ((0.01,0.0),(0.01,0.02),(0.02,0.05),(0.05,0.05),(0.05,0.1)):
    print('T=%.3fs L=%.3fs  ZOH rms=%.4f  linear-extrap rms=%.4f'%(T,L,run(T,L,'zoh'),run(T,L,'lin')))
