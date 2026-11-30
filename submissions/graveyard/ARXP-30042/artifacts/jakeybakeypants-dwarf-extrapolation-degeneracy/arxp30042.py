# Toy halo-model check: dN/dlnMh ~ Mh^-0.9 (low-mass power law), M* = 5e10 (Mh/1e12)^gamma anchored at the massive end.
# How strongly does the predicted dwarf abundance (number at M*=1e7 relative to M*=1e10) depend on the unconstrained slope gamma?
import math
print('gamma  slope_dlnN/dlnM*  N(1e7)/N(1e10)')
for g in (1.0,1.5,2.0,2.5,3.0):
    s=-0.9/g                      # d ln(dN/dlnM*) / d ln M*
    ratio=(1e7/1e10)**s
    print(f'{g:4.1f}   {s:8.3f}   {ratio:10.3e}')
