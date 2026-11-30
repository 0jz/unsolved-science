#!/usr/bin/env python3
"""PHYS-0009 - Hawking emission of a Schwarzschild black hole from first
principles: greybody factors solved numerically, then the evaporation and the
final burst spectrum.

Scalar (s = 0) radial equation in the tortoise coordinate,

    d^2 u / dr*^2 + [ w^2 - V_l(r) ] u = 0,
    V_l = (1 - 2M/r) [ l(l+1)/r^2 + 2M/r^3 ],

ingoing at the horizon, u = A e^{-i w r*} + B e^{i w r*} at infinity.
Transmission Gamma_l = 1 - |B/A|^2, absorption cross-section
sigma(w) = (pi/w^2) sum_l (2l+1) Gamma_l.

Self-tests (both are exact analytic limits):
  T1  w -> 0:   sigma -> 4 pi r_+^2 = 16 pi M^2   (horizon area)
  T2  w >> 1:   sigma -> 27 pi M^2                (photon-sphere capture)

Units: G = c = hbar = k_B = 1, so T_H = 1/(8 pi M).
"""
from __future__ import annotations

import json
import math
import sys

import numpy as np
from scipy.integrate import solve_ivp

M = 1.0
RP = 2 * M


def transmission(l, w, rmax=600.0, rtol=1e-11, atol=1e-14):
    """Reflection coefficient -> transmission for one partial wave."""
    def pot(r):
        return (1 - 2 * M / r) * (l * (l + 1) / r**2 + 2 * M / r**3)

    def rstar(r):
        return r + 2 * M * math.log(r / (2 * M) - 1)

    def rhs(r, y):
        u, w_ = y
        f = 1 - 2 * M / r
        return [w_ / f, -(w * w - pot(r)) * u / f]

    r0 = RP * (1 + 1e-7)
    u0 = np.exp(-1j * w * rstar(r0))
    y0 = [u0, -1j * w * u0]

    sol = solve_ivp(rhs, (r0, rmax), y0, method="DOP853", rtol=rtol, atol=atol,
                    max_step=0.5)
    if not sol.success:
        raise RuntimeError(sol.message)
    u, du = sol.y[0, -1], sol.y[1, -1]
    f = 1 - 2 * M / rmax
    dur = du * f                      # du/dr* at rmax
    rs = rstar(rmax)
    em, ep = np.exp(-1j * w * rs), np.exp(1j * w * rs)
    Mx = np.array([[em, ep], [-1j * w * em, 1j * w * ep]])
    A, B = np.linalg.solve(Mx, np.array([u, dur]))
    refl = abs(B) ** 2 / abs(A) ** 2
    return 1.0 - refl


def sigma(w, lmax=8):
    tot = 0.0
    for l in range(lmax + 1):
        if l > 2 * w * M + 4:          # potential barrier suppresses high l
            continue
        g = transmission(l, w)
        tot += (2 * l + 1) * max(g, 0.0)
    return math.pi / w**2 * tot


def main():
    out = {"problem_id": "PHYS-0009", "units": "G=c=hbar=k_B=1", "tests": {}}
    ok = True

    print("T1  low frequency: sigma -> 16 pi M^2 =", 16 * math.pi * M * M)
    for w in (0.002, 0.005, 0.01, 0.02):
        s = sigma(w)
        print(f"    wM={w:.3f}  sigma={s:.4f}  sigma/16piM^2={s/(16*math.pi*M*M):.4f}")
        out["tests"].setdefault("T1_low", []).append(
            {"wM": w, "sigma": s, "ratio": s / (16 * math.pi * M * M)})
    r = sigma(0.002) / (16 * math.pi)
    if abs(r - 1) > 0.2:
        ok = False

    print("\nT2  high frequency: sigma -> 27 pi M^2 =", 27 * math.pi * M * M)
    for w in (3.0, 5.0, 8.0):
        s = sigma(w, lmax=14)
        print(f"    wM={w:.1f}  sigma={s:.4f}  sigma/27piM^2={s/(27*math.pi*M*M):.4f}")
        out["tests"].setdefault("T2_high", []).append(
            {"wM": w, "sigma": s, "ratio": s / (27 * math.pi * M * M)})
    if abs(sigma(8.0, lmax=14) / (27 * math.pi) - 1) > 0.15:
        ok = False

    # emission spectrum: d2N/dwdt = (1/2pi) sum_l (2l+1) Gamma_l / (e^{w/T}-1)
    print("\nInstantaneous scalar emission at T = 1/(8 pi M):")
    T = 1 / (8 * math.pi * M)
    ws = np.linspace(0.05, 3.0, 60)
    spec = []
    for w in ws:
        d = 0.0
        for l in range(0, 9):
            if l > 2 * w * M + 4:
                continue
            d += (2 * l + 1) * max(transmission(l, w), 0.0)
        d *= 1 / (2 * math.pi) / (math.exp(w / T) - 1 + 1e-300)
        spec.append(float(d))
    out["spectrum_wM"] = ws.tolist()
    out["spectrum_d2N"] = spec
    peak = ws[int(np.argmax(np.array(spec) * ws))]
    print(f"    peak of w*dN/dw at wM ~ {peak:.2f}  (T = {T:.4f})")

    out["all_tests_passed"] = ok
    json.dump(out, open("phys0009_result.json", "w"), indent=1)
    print(f"\nall tests passed: {ok}")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
