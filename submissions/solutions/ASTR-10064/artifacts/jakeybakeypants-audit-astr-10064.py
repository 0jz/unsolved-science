#!/usr/bin/env python3
"""ASTR-10064 audit: thermal WIMP freeze-out. Numerically integrates the Boltzmann equation
dY/dx = -(lam/x^2)(Y^2-Yeq^2), lam = 0.264 (g*s/sqrt(g*)) m Mpl <sigma v>, for m=100 GeV, g*=90 (constant),
s-wave <sigma v>; finds <sigma v> giving Omega h^2 = 0.120 (Planck 2018). Stdlib only."""
import math, json
MPL=1.22089e19; G=2; GS=90.0; M=100.0
def yeq(x): return 0.145*(G/GS)*x**1.5*math.exp(-x)   # g_chi=2, nonrel.
def relic(sv):  # sv in GeV^-2
    lam=0.264*math.sqrt(GS)*M*MPL*sv
    # integrate in ln x with implicit-ish stiff handling via small steps
    x=1.0; y=yeq(x); lx=math.log(x)
    while x<1000:
        h=0.002; x_new=x*math.exp(h)
        # backward Euler in Y for stiffness: solve quadratic
        a=lam/x_new**2*(x_new-x)  # dx = x_new-x
        ye=yeq(x_new)
        # y_new = y - a*(y_new^2 - ye^2)  -> a y^2 + y - (y + a ye^2)=0
        c=y+a*ye*ye
        y=(-1+math.sqrt(1+4*a*c))/(2*a); x=x_new
    s0_over_rhoc_h2=2.742e8/ (1.0)  # Omega h^2 = m Y0 * 2.742e8 /GeV
    return M*y*2.742e8, y
lo,hi=1e-10,1e-7
for _ in range(40):
    mid=math.sqrt(lo*hi)
    if relic(mid)[0]>0.120: lo=mid
    else: hi=mid
sv=math.sqrt(lo*hi); om,y=relic(sv)
GEV2_TO_CM3S=1.1667e-17
print(json.dumps({'m_GeV':M,'g_star':GS,'sigma_v_GeV-2':sv,'sigma_v_cm3_per_s':sv*GEV2_TO_CM3S,'Omega_h2':om,'Y_inf':y},indent=1))
