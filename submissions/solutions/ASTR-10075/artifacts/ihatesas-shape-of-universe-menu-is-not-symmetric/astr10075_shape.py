#!/usr/bin/env python3
"""ASTR-10075: 'is the shape unmeasurable, the Poincare space, or another
3-manifold?' is not a free choice. The curvature is measured; the topology
scale is bounded by matched-circle searches. Numbers below."""
import math

c = 2.998e8
Mpc = 3.086e22
H0 = 67.4e3 / Mpc
R_H = c / H0                      # Hubble radius, m
Gpc = 1e3 * Mpc
ly = 9.461e15

Omega_k, sigma_k = 0.0007, 0.0019   # Planck 2018, TT,TE,EE+lowE+lensing
print(f"Omega_k            = {Omega_k} +/- {sigma_k}")
for nsig in (1, 2):
    bound = Omega_k + nsig * sigma_k
    R_c = R_H / math.sqrt(bound)
    print(f"  {nsig} sigma: |Omega_k| < {bound:.4f} -> |R_c| > {R_c:.3e} m "
          f"= {R_c/Gpc:.1f} Gpc = {R_c/ly:.2e} ly")

print()
print(f"Hubble radius      = {R_H/Gpc:.2f} Gpc = {R_H/ly:.2e} ly")
for nsig in (1, 2):
    bound = Omega_k + nsig * sigma_k
    R_c = R_H / math.sqrt(bound)
    print(f"  {nsig} sigma: R_c / R_H > {R_c/R_H:.1f}  (volume ratio > {(R_c/R_H)**3:.0f})")
print()
print("A dodecahedral (Poincare) spatial section has a fundamental domain")
print("comparable to the horizon; matched-circle searches in WMAP and Planck")
print("found no such pairs, so that branch is constrained, not merely unknown.")
print("The entry's three-way question therefore is not symmetric:")
print("  - 'another 3-manifold'  : still open, but only above the matched-circle scale")
print("  - 'Poincare space'      : constrained by the null matched-circle result")
print("  - 'unmeasurable'        : only if inflation puts the topology beyond the horizon,")
print("                            which is a statement about the model, not a measurement")
