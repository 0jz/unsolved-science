#!/usr/bin/env python3
"""Flat LCDM geometry check for ASTR-10070. Stdlib only.
Holding the CMB acoustic angle theta*=rs/D_M and omega_m, omega_b fixed, find the
fractional sound-horizon reduction needed to raise H0 from 67.4 to 73.0 km/s/Mpc.
Parameters (omega_m=0.143, omega_b=0.0224, z*=1090, Neff=3.046, T0=2.7255 K) are typed
round values, not fetched; no EDE physics is simulated."""
import json, math
wm,wb=0.143,0.0224; zs=1090.0
wg=2.4728e-5; wr=wg*(1+0.2271*3.046)   # photons+neutrinos (omega_r)
def E2(z,h):
    wl=h*h-wm-wr
    return (wm*(1+z)**3+wr*(1+z)**4+wl)/(h*h)
def integ(f,a,b,n=20000):
    # Simpson in ln(1+z)
    la,lb=math.log(1+a),math.log(1+b); hh=(lb-la)/n; s=f(a)*(1+a)+f(b)*(1+b)
    for i in range(1,n):
        z=math.exp(la+i*hh)-1; s+=(4 if i%2 else 2)*f(z)*(1+z)
    return s*hh/3
def DM(h): return 2.998e5/(100*h)*integ(lambda z:1/math.sqrt(E2(z,h)),0,zs)
def rs(h):
    R=lambda z:0.75*wb/wg/(1+z)  # 3 rho_b/4 rho_g
    return 2.998e5/(100*h)*integ(lambda z:1/math.sqrt(3*(1+R(z)))/math.sqrt(E2(z,h)),zs,1e8,40000)
out={}
for H0 in (67.4,73.0):
    h=H0/100; out[f'H0={H0}']=dict(DM_Mpc=round(DM(h),1),rs_Mpc=round(rs(h),2),theta100=round(100*rs(h)/DM(h),4))
r0=out['H0=67.4']; r1=out['H0=73.0']
need=(r1['DM_Mpc']/r0['DM_Mpc'])*r0['rs_Mpc']  # rs allowed at 73 to keep theta
out['rs_needed_at_H0_73']=round(need,2)
out['fractional_rs_reduction_pct']=round(100*(1-need/rs(0.73)),2)
print(json.dumps(out,indent=1))
