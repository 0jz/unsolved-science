#!/usr/bin/env python3
"""PHYS-0003: Boltzmann-brain domination in any volume-weighted measure on an
eternal de Sitter / eternally inflating phase.

Entropy accounting (k_B = 1):
  S_dS   = 3*pi/(G_N * Lambda)            Gibbons-Hawking de Sitter entropy
  S_ours ~ 1.0e104                        entropy of the observable universe
                                          (CMB + matter, Egan & Lineweaver 2010)
  S_BB   ~ 1e26                           thermodynamic entropy of a minimal
                                          observer (~1 kg of matter, a few k_B
                                          per baryon)
Fluctuation probability in a thermal de Sitter vacuum: P ~ exp(-dS) with
dS = S_dS - S_config.
"""
import math

c = 2.998e8
G = 6.674e-11
hbar = 1.055e-34
kB = 1.381e-23
yr = 3.156e7
Mpc = 3.086e22

H0 = 67.4e3 / Mpc                 # s^-1
Lambda = 3 * H0**2 / c**2         # m^-2
L_dS = math.sqrt(3 / Lambda)      # Hubble radius of the de Sitter horizon
lP2 = hbar * G / c**3             # Planck area
S_dS = 3 * math.pi / (Lambda * lP2)  # Gibbons-Hawking, nats (= k_B units)
S_ours = 1.0e104
S_BB = 1.0e26

print(f"H0                = {H0:.3e} s^-1  ({1/H0/yr:.3e} yr)")
print(f"de Sitter radius  = {L_dS:.3e} m = {L_dS/Mpc/1e3:.3f} Gpc")
print(f"S_dS              = {S_dS:.3e} k_B")
print(f"S_ours            = {S_ours:.3e} k_B")
print(f"S_BB              = {S_BB:.3e} k_B")
print()

# Probability ratio: one Boltzmann brain vs one entire observer universe.
log_ratio = S_ours - S_BB          # ln[P(BB)/P(ours)] = dS_ours - dS_BB
print(f"ln[P(one BB)/P(our universe)] = S_ours - S_BB = {log_ratio:.3e}")
print(f"  -> a single Boltzmann brain is favoured by e^{log_ratio:.2e}")
print()

# Number of BBs per horizon volume over one recurrence time.
log10_t_rec = math.log10(1 / H0) + S_dS / math.log(10)
print(f"recurrence time   = H0^-1 * exp(S_dS) = 10^{log10_t_rec:.3e} s")
print(f"                  = 10^{log10_t_rec - math.log10(yr):.3e} yr")
print(f"BBs per horizon volume per recurrence time ~ exp(S_BB) = 10^{S_BB/math.log(10):.3e}")
print()

# Any volume weighting multiplies both sides equally: the ratio is unchanged.
for w in (1e-120, 1.0, 1e120):
    print(f"volume weight {w:.0e}: ln[P(BB)/P(ours)] is unchanged at {log_ratio:.3e}")
print()
print("Escape requires a non-local (census) measure or a dynamical selection")
print("principle; both need a cutoff, and different cutoffs (proper time,")
print("scale factor, causal patch) give different answers.")
