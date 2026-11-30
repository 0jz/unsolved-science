#!/usr/bin/env python3
"""CHEM-10008 audit: why a static-site descriptor metric is not enough for 'dynamic evolution'.
4-electron OER thermodynamic volcano: dG_OOH = dG_OH + 3.2 eV (scaling relation) leaves one descriptor
x = dG_O - dG_OH. Limiting step = max of 4 step free energies; overpotential eta = max/e - 1.23 V.
Then, if scaling is broken by delta eV (e.g. a dynamically formed dual site), eta_min shrinks.
Stdlib only; deterministic grid scan; no experimental data."""
import json
def eta(x,off,delta=0.0):
    # choose dG_OH=a so steps balance; scan a, x
    best=9
    for i in range(-100,301):
        a=i/100
        oh=a; o=a+x; ooh=a+off-delta
        steps=(oh,o-oh,ooh-o,4.92-ooh)
        best=min(best,max(steps)-1.23)
    return best
res={}
for delta in (0.0,0.1,0.2,0.3,0.4):
    e=min(eta(x/100,3.2,delta) for x in range(0,301))
    res['scaling_broken_by_%.1f_eV'%delta]=round(e,3)
print(json.dumps(res,indent=1))
