#!/usr/bin/env python3
"""PHYS-0009: detecting Hawking radiation from an astrophysical black hole is
blocked by the cosmic microwave background: the hole is a net *absorber* until
T_H > T_CMB, which needs M < 4.4e22 kg.

T_H = hbar c^3 / (8 pi G M k_B),  L = hbar c^6 / (15360 pi G^2 M^2),
t_evap = 5120 pi G^2 M^3 / (hbar c^4).
"""
import math

hbar = 1.055e-34
c = 2.998e8
G = 6.674e-11
kB = 1.381e-23
sigma = 5.670e-8
Msun = 1.989e30
yr = 3.156e7
T_CMB = 2.72548


def T_H(M):
    return hbar * c**3 / (8 * math.pi * G * M * kB)


def L_H(M):
    return hbar * c**6 / (15360 * math.pi * G**2 * M**2)


def t_evap(M):
    return 5120 * math.pi * G**2 * M**3 / (hbar * c**4)


print(f"{'M':>18} {'T_H [K]':>12} {'L_H [W]':>12} {'t_evap [yr]':>12} {'L_net/L_H':>11}")
for label, M in (
    ("10 Msun", 10 * Msun),
    ("Sgr A* (4.3e6 Msun)", 4.3e6 * Msun),
    ("M87* (6.5e9 Msun)", 6.5e9 * Msun),
    ("1e12 kg PBH", 1e12),
    ("4.4e22 kg", 4.4e22),
    ("1e11 kg PBH", 1e11),
):
    th = T_H(M)
    lh = L_H(M)
    ln = 1 - (T_CMB / th) ** 4
    print(f"{label:>18} {th:12.3e} {lh:12.3e} {t_evap(M)/yr:12.2e} {ln:+11.3e}")

print()
M_bal = hbar * c**3 / (8 * math.pi * G * kB * T_CMB)
print(f"Mass at which T_H = T_CMB: {M_bal:.3e} kg = {M_bal/Msun:.2e} Msun "
      f"= {M_bal/5.972e24:.4f} M_Earth")
print(f"For a 10 Msun hole the CMB bath overwhelms the signal by "
      f"{(T_CMB/T_H(10*Msun))**4:.2e}")
print()
# Stellar-mass hole at 1 kpc: flux received, compared with CMB background.
kpc = 3.086e19
for M in (10 * Msun, 1e12):
    F = L_H(M) / (4 * math.pi * (1e3 * kpc) ** 2)
    print(f"M={M:.1e} kg at 1 kpc: received flux = {F:.3e} W/m^2")
print()
print("Only sub-lunar-mass primordial holes are net emitters; stellar-mass")
print("Hawking radiation is unobservable in principle, not just in practice.")
