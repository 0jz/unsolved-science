#!/usr/bin/env python3
# Harmonic O-H vs O-D stretch: zero-point energy and thermal occupation at 300 K.
# Input assumption (not a citation): O-H stretch wavenumber 3650 cm^-1 treated as a local diatomic oscillator.
import math
kB=0.695034800  # cm^-1/K
mO,mH,mD=15.9949,1.007825,2.014102
def mu(a,b): return a*b/(a+b)
wH=3650.0
wD=wH*math.sqrt(mu(mO,mH)/mu(mO,mD))
print('omega_OH=%.1f omega_OD=%.1f ratio=%.4f'%(wH,wD,wH/wD))
print('ZPE OH=%.1f OD=%.1f diff=%.1f cm^-1 (= %.3f kJ/mol)'%(wH/2,wD/2,(wH-wD)/2,(wH-wD)/2*0.0119627))
for T in (150,300,600):
    for w,n in ((wH,'OH'),(wD,'OD')):
        x=math.exp(-w/(kB*T)); print('T=%d %s P(v>=1)=%.3e'%(T,n,x))
kT=kB*300
print('kT(300K)=%.1f cm^-1; ZPE diff / kT = %.2f'%(kT,(wH-wD)/2/kT))
