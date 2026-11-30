#!/usr/bin/env python3
"""PHYS-0006: the superradiance condition omega < m Omega_H is necessary but not
sufficient for an instability. The mode must also be *trapped* (a bound state
inside the potential well), and the growth rate must beat the Hubble rate.

For a massive scalar of mass mu on Kerr, bound states exist only for
omega^2 < mu^2 with omega_R ~ mu (1 - alpha^2/(2 n^2)), alpha = G M mu.
Continuum modes with omega < m Omega_H carry positive flux to infinity and no
cloud forms.
"""
import math

G = 6.674e-11
c = 2.998e8
hbar = 1.055e-34
eV = 1.602e-19
Msun = 1.989e30
Mpc = 3.086e22
H0 = 67.4e3 / Mpc


def kerr(a_star, M_msun):
    M = G * M_msun * Msun / c**2          # mass in metres
    rp = M * (1 + math.sqrt(1 - a_star**2))
    Omega_H = a_star / (2 * rp)           # rad / m
    return M, rp, Omega_H


print(f"{'M [Msun]':>10} {'a*':>5} {'r+ [m]':>12} {'Omega_H [eV]':>16} {'mu band [eV]':>26}")
for M_msun, a_star in ((10, 0.9), (10, 0.99), (30, 0.9), (1e6, 0.9)):
    M, rp, OH = kerr(a_star, M_msun)
    OH_eV = OH * hbar * c / eV
    # l = m = 1: alpha = G M mu <~ 0.5 for the fastest bound state
    mu_max = OH_eV / (1 - 0.5**2 / 2)
    mu_min = OH_eV / 2
    print(f"{M_msun:>10.0e} {a_star:>5} {rp:>12.3e} {OH_eV:>16.3e} "
          f"{mu_min:>11.2e} - {mu_max:.2e}")

print()
print("Trapping condition (massive field): omega_R^2 < mu^2, equivalently")
print("mu > omega_R; the cloud exists only for 0.5 Omega_H <~ mu <~ 1.14 Omega_H")
print("for l = m = 1. Modes with omega > mu escape, so the bare condition")
print("omega < m Omega_H alone selects a set that contains non-growing modes.")
print()

# Growth must beat expansion for a cloud to form at all.
for M_msun, a_star in ((10, 0.9), (30, 0.9)):
    M, rp, OH = kerr(a_star, M_msun)
    OH_s = OH * c                          # rad / s
    # fastest l=m=1 growth rate, Gamma ~ (a*/24) alpha^9 / M  (Detweiler; standard fit)
    alpha = 0.4
    Gamma = (a_star / 24.0) * alpha**9 / M * c
    print(f"M={M_msun:.0f} Msun, a*={a_star}: Omega_H = {OH_s:.2e} s^-1, "
          f"Gamma_SR(alpha=0.4) = {Gamma:.2e} s^-1, H0 = {H0:.2e} s^-1, "
          f"Gamma/H0 = {Gamma/H0:.1e}")
print()
print("An instability that is slower than H0 never saturates within a Hubble")
print("time: the 'endpoint' the spec asks for does not exist for it.")
