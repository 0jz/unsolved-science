#!/usr/bin/env python3
"""ASTR-10063 audit: the DM mass range is unconstrained by the question. For local rho=0.4 GeV/cm^3 and
virial v=220 km/s compute, per candidate mass m: de Broglie wavelength, number density, and occupation number
per de Broglie volume (>>1 => classical wave, <<1 => particle). Stdlib only; CODATA constants."""
import math, json
HBARC_EV_CM=1.973269804e-5   # eV cm
RHO_EV_CM3=0.4e9; V=220e5/2.99792458e10  # v/c
res={}
for m_eV in (1e-22,1e-18,1e-5,1e0,1e9,1e11,1e14):
    lam=2*math.pi*HBARC_EV_CM/(m_eV*V)       # cm
    n=RHO_EV_CM3/m_eV                          # cm^-3
    occ=n*lam**3
    res['m=%.0e eV'%m_eV]={'de_broglie_cm':float('%.3e'%lam),'n_per_cm3':float('%.3e'%n),'occupation':float('%.3e'%occ),
        'regime':'classical wave' if occ>1 else 'particle'}
cross=None
lo,hi=-22.0,14.0
f=lambda lm: RHO_EV_CM3/10**lm*(2*math.pi*HBARC_EV_CM/(10**lm*V))**3-1
for _ in range(100):
    mid=(lo+hi)/2
    if f(mid)>0: lo=mid
    else: hi=mid
res['occupation_equals_1_at_m_eV']=float('%.3e'%10**lo)
res['mass_span_orders_of_magnitude_in_table']=36
print(json.dumps(res,indent=1))
