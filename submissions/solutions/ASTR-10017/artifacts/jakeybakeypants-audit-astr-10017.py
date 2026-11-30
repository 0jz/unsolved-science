#!/usr/bin/env python3
"""Offline spec audit for ASTR-10017 (fast magnetic reconnection). Stdlib only.
Computes Sweet-Parker inflow rate vs ~0.01-0.1 observed/plasmoid rate for
representative Lundquist numbers (order-of-magnitude parameters, typed from literature)."""
import json, math
mu0=4e-7*math.pi
def S(L,B,n,eta_m2s):  # Lundquist number, protons
    vA=B/math.sqrt(mu0*n*1.6726e-27)
    return L*vA/eta_m2s, vA
cases={ # L[m], B[T], n[m^-3], magnetic diffusivity [m^2/s] (Spitzer ~ 1e9/T^1.5 *... via T)
 'solar_corona_flare':(1e7,1e-2,1e16,0.4),   # T~1e7K -> eta~0.4 m^2/s? (Spitzer 1e9 /T^1.5 *lnL/ ... rough)
 'magnetosphere_tail':(1e7,2e-8,3e5,1e5),
 'lab_MRX':(0.1,1e-2,1e19,1e2)}
out={}
for k,(L,B,n,eta) in cases.items():
    s,vA=S(L,B,n,eta)
    out[k]=dict(S=s,vA_m_s=vA,sweet_parker_rate=s**-0.5,plasmoid_rate=0.01,
      speedup_needed=0.01/s**-0.5,above_critical_1e4=s>1e4)
print(json.dumps(out,indent=1))
