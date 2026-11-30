#!/usr/bin/env python3
"""Offline spec audit for GEO-10001 (Theia / giant impact). Stdlib only.
Computes the Earth-Moon angular momentum budget and the oxygen-isotope tolerance
a verifier would need, from published constants."""
import json, math
G=6.674e-11; ME=5.972e24; MM=7.342e22; RE=6.371e6
a=3.844e8; Tsid=27.321661*86400; Tday=86164.0905
I_E=0.3307*ME*RE**2
L_E=I_E*2*math.pi/Tday
n=2*math.pi/Tsid
mu=ME*MM/(ME+MM)
L_orb=mu*math.sqrt(G*(ME+MM)*a)
L_sys=L_E+L_orb
# Early-state Earth spin if Moon orbital momentum were returned to Earth (no losses)
L_orb_ratio=L_orb/L_E
# Roche limit (rigid) for Moon density
rho_M=3344.0; Roche=RE*2.456*(5514.0/rho_M)**(1/3)
# Isotope: Earth-Moon d17O difference reported ~ -1 +/- 5 ppm (Young 2016); Theia/Earth would need
# match within that; estimate Mars-like impactor d17O offset ~ 300 ppm
tol=5.0; offset=300.0
out=dict(L_earth_spin=L_E,L_moon_orbit=L_orb,L_system=L_sys,
 orbit_over_spin=L_orb_ratio,roche_limit_m=Roche,roche_in_earth_radii=Roche/RE,
 lunar_dist_in_earth_radii=a/RE,isotope_tolerance_ppm=tol,
 offset_if_distinct_impactor_ppm=offset,
 offset_over_tolerance=offset/tol)
print(json.dumps(out,indent=1))
assert 3e34<L_sys<4e34
