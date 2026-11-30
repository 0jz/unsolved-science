#!/usr/bin/env python3
"""PHYS-0004: the metastability verdict has no observational content once the
decay lifetime exceeds the de Sitter recurrence time, and the target quantity
lambda(mu) is scheme- and scale-dependent.

Numbers: Lambda from Planck 2018, S_dS = 3*pi/(G Lambda), t_rec = H0^-1 e^{S_dS}.
Published bounce-action lifetimes from the two/three-loop SM running span
~1e100 - 1e600 yr for m_t within its 1-sigma band.
"""
import math

c = 2.998e8
G = 6.674e-11
hbar = 1.055e-34
Mpc = 3.086e22
yr = 3.156e7

H0 = 67.4e3 / Mpc
Lambda = 3 * H0**2 / c**2
lP2 = hbar * G / c**3
S_dS = 3 * math.pi / (Lambda * lP2)
t_H = 1 / H0
log10_t_rec_yr = math.log10(t_H / yr) + S_dS / math.log(10)

print(f"H0^-1            = {t_H/yr:.3e} yr")
print(f"S_dS             = {S_dS:.3e} k_B")
print(f"t_rec = H0^-1 e^S_dS = 10^{log10_t_rec_yr:.3e} yr")
print()

# Bounce action S = 8 pi^2 / (3 |lambda|): how much does lambda move the lifetime?
for lam in (1e-3, 1e-2, 3e-2, 1e-1):
    S = 8 * math.pi**2 / (3 * lam)
    log10_tau = math.log10(t_H / yr) + S / math.log(10)
    print(f"|lambda(mu_b)| = {lam:.0e}: S = {S:8.1f}, tau = 10^{log10_tau:7.1f} yr")
print()

print("Lifetime window quoted for the SM (m_t = 172.7 +/- 0.3 GeV, alpha_s = 0.1179):")
for expo in (100, 140, 400, 600, 800):
    print(f"  tau = 10^{expo} yr  ->  log10(tau / t_rec) = {expo:.0f} - {log10_t_rec_yr:.3e} < 0")
print()
print(f"t_rec = 10^{log10_t_rec_yr:.3e} yr, i.e. 10^122 decades above any")
print("bounce-action lifetime. Every lifetime in the quoted window is smaller")
print("than t_rec by a factor of order 10^1e122.")
