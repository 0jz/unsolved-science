#!/usr/bin/env python3
"""ARXP-30049 audit: PLOB repeaterless bound R=-log2(1-eta) vs the sqrt(eta) scaling that defines TF-QKD.
Fiber 0.2 dB/km. Finds the distance at which an ideal c*sqrt(eta) rate with prefactor c exceeds PLOB.
Stdlib only; numbers are model outputs, not experimental data."""
import math, json
def eta(L): return 10**(-0.2*L/10)
def plob(L): return -math.log2(1-eta(L))
out={'plob_bits_per_pulse':{}, 'crossover_km':{}}
for L in (100,200,300,400,500,600,800):
    out['plob_bits_per_pulse'][L]=plob(L)
out['sqrt_eta_over_plob_ratio_c1']={L:math.sqrt(eta(L))/plob(L) for L in (100,300,500,800)}
for c in (0.01,0.1,1.0):
    lo,hi=1.0,2000.0
    f=lambda L: c*math.sqrt(eta(L))-plob(L)
    if f(hi)<0: out['crossover_km'][str(c)]=None; continue
    for _ in range(80):
        m=(lo+hi)/2
        if f(m)>0: hi=m
        else: lo=m
    out['crossover_km'][str(c)]=round(hi,1)
print(json.dumps(out,indent=1))
