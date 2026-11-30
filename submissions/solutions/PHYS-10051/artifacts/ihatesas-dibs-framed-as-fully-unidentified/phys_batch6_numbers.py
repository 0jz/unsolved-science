#!/usr/bin/env python3
"""Numbers for batch 6: hierarchy ratio, inflation observables, gallium deficit."""
import math

# --- PHYS-10029: the number missing from the statement -------------------
G, mp, hbar, c = 6.67430e-11, 1.67262192e-27, 1.054571817e-34, 2.99792458e8
alpha_G = G * mp**2 / (hbar * c)
alpha_s = 0.1179                      # PDG, at M_Z
print(f"alpha_G (two protons)      = {alpha_G:.3e}")
print(f"alpha_s(M_Z)               = {alpha_s}")
print(f"alpha_s / alpha_G          = {alpha_s/alpha_G:.2e}   <- 'on the order of'")
M_Pl, M_Z = 1.2209e19, 91.1876
print(f"M_Pl / M_Z                 = {M_Pl/M_Z:.2e}")
print()

# --- ASTR-10076: what 'is inflation correct' would have to mean ----------
ns, sig = 0.9649, 0.0042
print(f"n_s                        = {ns} +/- {sig}  ({abs(ns-1)/sig:.1f} sigma from 1)")
r_max = 0.036
print(f"r (95%, BICEP/Keck 2021)   < {r_max}")
V14 = 3.3e16 * (r_max / 0.01) ** 0.25
print(f"V^(1/4) bound              < {V14:.2e} GeV")
print(f"e-folds to solve horizon   N >~ 60  (ln(a_end/a_start))")
print()

# --- PHYS-10047: the deficit the statement omits -------------------------
for label, R, s in (("combined gallium", 0.84, 0.05),):
    print(f"{label:24s} R = {R} +/- {s} -> deficit {1-R:.2f} = {(1-R)/s:.1f} sigma")
print()

# --- PHYS-10036: what lattice QCD already returns ------------------------
print("lattice QCD: m_p = 938.272 MeV reproduced to ~1% (BMW 2008);")
print("nuclei with A > 4 from first principles remains the open part.")
