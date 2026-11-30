#!/usr/bin/env python3
"""CHEM-10009 audit: point-nucleus Dirac 1s hydrogenic energy E=mc^2(sqrt(1-(Z a)^2)-1).
Shows the Z=1/alpha ~137.036 singularity of the point-nucleus model (a model boundary, not an end of the
periodic table: finite nuclear size is known to move it, which is NOT computed here) and the relativistic
1s radial contraction factor sqrt(1-(Z a)^2). Stdlib only."""
import math, json
A=1/137.035999084; MC2_EV=510998.95
out={'Z_crit_point_nucleus':1/A,'rows':{}}
for Z in (1,79,92,112,118,126,137):
    g=math.sqrt(1-(Z*A)**2)
    out['rows'][Z]={'gamma_1s':round(g,5),'E1s_rel_keV':round(-(1-g)*MC2_EV/1e3,3),
     'E1s_nonrel_keV':round(-(Z*A)**2/2*MC2_EV/1e3,3),'rel_over_nonrel_binding':round((1-g)/((Z*A)**2/2),4)}
print(json.dumps(out,indent=1))
