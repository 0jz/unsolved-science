#!/usr/bin/env python3
"""Offline spec audit for ASTR-10044 (M-sigma). Stdlib only.
Compares published empirical slopes with the King (2003) momentum-driven feedback
prediction M = f_g*kappa*sigma^4/(pi G^2), showing a numeric 'match' is slope-ambiguous."""
import json, math
G=6.674e-11; Msun=1.989e30; c=2.998e8
kappa=0.0398   # m^2/kg electron scattering (0.398 cm^2/g)
fg=0.16
fits={'KormendyHo2013':(8.49,4.38),'McConnellMa2013':(8.32,5.64),'GrahamScott2013':(8.22,5.0)}
def logM(a,b,s): return a+b*math.log10(s/200.0)
sig=[70,100,200,300]
res={}
for k,(a,b) in fits.items():
    res[k]={str(s):round(logM(a,b,s),3) for s in sig}
def king(s): return fg*kappa*(s*1e3)**4/(math.pi*G**2)/Msun
res['King2003_log10M']={str(s):round(math.log10(king(s)),3) for s in sig}
spread={str(s):round(max(logM(a,b,s) for a,b in fits.values())-min(logM(a,b,s) for a,b in fits.values()),3) for s in sig}
res['fit_spread_dex']=spread
res['intrinsic_scatter_dex_quoted']=0.3
print(json.dumps(res,indent=1))
