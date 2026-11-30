#!/usr/bin/env python3
"""PHYS-10020: Standard-Model electroweak baryogenesis as the origin of the
matter-antimatter asymmetry. Two independent quantitative obstructions:
the CP violation (Jarlskog invariant) and the order of the electroweak phase
transition."""
import math

eta_obs = 6.1e-10          # baryon-to-photon ratio (Planck)
mH = 125.25                # GeV
mH_crit = 72.0             # GeV, lattice upper bound for a first-order EWPT

# Jarlskog invariant from Wolfenstein parameters (PDG central values)
lam, A, rhobar, etabar, delta = 0.22650, 0.790, 0.141, 0.357, 1.144
s12 = lam
s23 = A * lam**2
s13 = A * lam**3 * math.hypot(rhobar, etabar)
c12 = math.sqrt(1 - s12**2)
c23 = math.sqrt(1 - s23**2)
c13 = math.sqrt(1 - s13**2)
J = s12 * s23 * s13 * c12 * c23 * c13**2 * math.sin(delta)

print(f"observed eta_B          = {eta_obs:.2e}")
print(f"Jarlskog J (CKM)        = {J:.3e}")
print(f"SM EW-baryogenesis eta  ~ 1e-20 (standard estimate)")
print(f"shortfall               = {eta_obs/1e-20:.1e}")
print()
print(f"m_H = {mH} GeV; first-order EWPT requires m_H <~ {mH_crit} GeV")
print(f"  -> the SM transition is a crossover: no departure from equilibrium,")
print(f"     so the second Sakharov condition fails outright at m_H = {mH}.")
print()
print("Both obstructions are quantitative: the CKM phase supplies J ~ 3e-5, ten")
print("orders short of eta_B, and m_H is ~1.7x above the first-order bound.")
print()
print("A model that only adds CP violation cannot fix the second failure, and")
print("a model that only makes the transition first order still has eta ~ 1e-20.")
