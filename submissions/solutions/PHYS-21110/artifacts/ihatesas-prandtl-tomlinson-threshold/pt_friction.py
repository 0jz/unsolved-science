#!/usr/bin/env python3
"""Atomic-scale friction: the Prandtl-Tomlinson critical stiffness.

Model: a tip at position x, driven through a spring k at speed v over a
periodic potential V(x) = -E0 cos(2 pi x / a):

    gamma xdot = k (v t - x) - V'(x).

The static (stick) solutions exist while k + V''(x) > 0 everywhere, i.e. for
k > k_c = max |V''| = E0 (2 pi / a)^2.  Below k_c the tip slips, the motion is
stick-slip and the mean lateral force rises.  This script gives k_c in N/m and
locates the transition numerically.
"""
from __future__ import annotations

import numpy as np

EV = 1.602176634e-19
A0 = 0.3e-9          # lattice constant, m
E0 = 1.0 * EV        # corrugation amplitude, J


def kc(E0=E0, a=A0):
    return E0 * (2 * np.pi / a) ** 2


def mean_force(k, v=1e-3, gamma=1e-9, nsteps=400000, dt=1e-11, a=A0, E0_=E0):
    """Overdamped PT dynamics; returns the mean lateral force over the last half."""
    t = 0.0
    x = 0.0
    F = np.empty(nsteps)
    for i in range(nsteps):
        Fext = k * (v * t - x)
        dV = E0_ * (2 * np.pi / a) * np.sin(2 * np.pi * x / a)
        # linearly implicit in the spring term: stable for any k at fixed dt
        x = (x + dt * (k * v * t - dV) / gamma) / (1.0 + dt * k / gamma)
        t += dt
        F[i] = Fext
    return float(np.mean(F[nsteps // 2:]))


if __name__ == "__main__":
    print(f"E0 = {E0 / EV:.2f} eV, a = {A0 * 1e9:.2f} nm")
    print(f"k_c = E0 (2 pi / a)^2 = {kc():.2f} N/m")
    print()
    print("   k (N/m)   k/k_c    mean force (nN)")
    for frac in (0.2, 0.5, 0.8, 0.95, 1.05, 1.2, 2.0, 5.0):
        k = frac * kc()
        f = mean_force(k)
        print(f"  {k:8.2f}   {frac:5.2f}    {f * 1e9:8.3f}")
    print()
    print("Superlubricity sets in above k_c: the tip follows the drive smoothly")
    print("and the mean force drops; below k_c the stick-slip hysteresis gives")
    print("a finite friction even in the quasi-static limit.")
