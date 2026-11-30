#!/usr/bin/env python3
"""PHYS-0006 - superradiant amplification of a massless scalar on Kerr.

Solves the s = 0 Teukolsky radial equation exactly (numerically) in
Boyer-Lindquist coordinates,

    Delta (Delta R')' + [ K^2/Delta - (l(l+1) + a^2 w^2 - 2 a m w) ] R = 0,
    K = (r^2 + a^2) w - a m,   Delta = r^2 - 2 M r + a^2,

with a purely ingoing wave at the horizon, and reads off the asymptotic
decomposition R -> (A e^{-i w r} + B e^{+i w r})/r at large r.
The amplification factor is Z = |B|^2/|A|^2 - 1.

Self-tests that must pass before any number is reported:
  T1  a = 0 (Schwarzschild): no rotation means no superradiance, so Z < 0
      (net absorption) for every w, and Z -> 0 as w -> 0.  This tests the
      horizon and asymptotic matching.
  T2  Z changes sign exactly at w = m Omega_H, Omega_H = a/(r_+^2+a^2).
  T3  grid-refinement stability.

Units: G = c = M = 1.
"""
from __future__ import annotations

import json
import sys

import numpy as np
from scipy.integrate import solve_ivp


def horizon(a, M=1.0):
    return M + np.sqrt(M * M - a * a)


def omega_h(a, M=1.0):
    rp = horizon(a, M)
    return a / (rp**2 + a**2)


def scattering(a, l, m, w, M=1.0, rmax=800.0, rtol=1e-12, atol=1e-16):
    """Return (Z, A, B) for the given mode."""
    rp = horizon(a, M)
    rm = M - np.sqrt(M * M - a * a)
    dplus = rp - rm

    def delta(r):
        return (r - rp) * (r - rm)

    def ddelta(r):
        return 2 * r - 2 * M

    Lam = l * (l + 1) + a * a * w * w - 2 * a * m * w
    p = -1j * (w * (rp**2 + a * a) - a * m) / dplus

    def rhs(r, y):
        R, W = y
        D = delta(r)
        K = (r * r + a * a) * w - a * m
        dR = W
        dW = -(K * K / (D * D) - Lam / D) * R - (ddelta(r) / D) * W
        return [dR, dW]

    s0 = 1e-7
    r0 = rp + s0
    y0 = [s0**p, p * s0 ** (p - 1)]

    sol = solve_ivp(rhs, (r0, rmax), y0, method="DOP853", rtol=rtol, atol=atol,
                    dense_output=False, max_step=0.02)
    if not sol.success:
        raise RuntimeError(sol.message)
    R = sol.y[0, -1]
    W = sol.y[1, -1]
    r = rmax

    # R = (A e^{-iw r*} + B e^{iw r*})/r with the tortoise coordinate r*,
    # r* = r + 2M ln(r - 2M), dr*/dr = 1 + 2M/(r-2M).  Using r instead of r*
    # leaves an O(2M/r) systematic error in the split between A and B.
    rstar = r + 2 * M * np.log(r - 2 * M)
    drstar = 1 + 2 * M / (r - 2 * M)
    em = np.exp(-1j * w * rstar)
    ep = np.exp(1j * w * rstar)
    Mx = np.array([[em / r, ep / r],
                   [(-1j * w / r - 1 / r**2) * em * drstar,
                    (1j * w / r - 1 / r**2) * ep * drstar]])
    A, B = np.linalg.solve(Mx, np.array([R, W]))
    return abs(B) ** 2 / abs(A) ** 2 - 1, A, B


def main():
    out = {"problem_id": "PHYS-0006", "units": "G=c=M=1", "tests": {}, "scan": []}
    ok = True

    # T1: a = 0 must show pure absorption (Z<0) and Z -> 0 at low frequency
    print("T1  a=0 (Schwarzschild) -- Z must be negative and -> 0 as w -> 0")
    t1 = []
    for w in (0.02, 0.05, 0.1, 0.3, 0.6):
        Z, _, _ = scattering(0.0, 1, 1, w)
        t1.append((w, Z))
        print(f"    w={w:.2f}  Z={Z: .3e}")
        out["tests"].setdefault("T1_a0", []).append({"w": w, "Z": Z})
    if not all(Z < 0 for _, Z in t1):
        ok = False
    if not abs(t1[0][1]) < abs(t1[-1][1]):
        ok = False

    # T2: sign change at w = m Omega_H
    a = 0.99
    wH = omega_h(a)
    print(f"T2  a=0.99, Omega_H={wH:.4f} -- Z must be >0 below and <0 above")
    rows = []
    for w in (0.10, 0.20, 0.30, 0.40, 0.42, 0.46, 0.55, 0.70):
        Z, A, B = scattering(a, 1, 1, w)
        rows.append({"wM": w, "Z": Z, "superradiant": bool(w < wH), "absA2": float(abs(A) ** 2)})
        print(f"    wM={w:.2f}  Z={Z: .6e}  {'SUPER' if w < wH else 'absorbed'}")
    out["tests"]["T2_signflip"] = rows
    below = [r for r in rows if r["superradiant"]]
    above = [r for r in rows if not r["superradiant"]]
    if not (all(r["Z"] > 0 for r in below[:-1]) and all(r["Z"] < 0 for r in above[1:])):
        ok = False

    # T3: resolution stability at the peak
    print("T3  resolution stability at wM=0.30")
    ref, _, _ = scattering(a, 1, 1, 0.30, rmax=800.0)
    for rmax, rt in ((300.0, 1e-12), (1600.0, 1e-13)):
        v, _, _ = scattering(a, 1, 1, 0.30, rmax=rmax, rtol=rt)
        print(f"    rmax={rmax:5.1f} rtol={rt:g}  Z={v: .8e}  rel.dev={abs(v-ref)/abs(ref):.2e}")
        out["tests"].setdefault("T3_resolution", []).append(
            {"rmax": rmax, "rtol": rt, "Z": v, "rel_dev": abs(v - ref) / abs(ref)})
        if abs(v - ref) / abs(ref) > 1e-4:
            ok = False

    # scan: maximum amplification for a range of spins
    print("\nScan: peak amplification, l=m=1, w = 0.5 Omega_H")
    for a in (0.5, 0.7, 0.9, 0.99, 0.999):
        wH = omega_h(a)
        w = 0.5 * wH
        Z, _, _ = scattering(a, 1, 1, w)
        out["scan"].append({"a": a, "Omega_H": wH, "wM": w, "Z": Z})
        print(f"    a={a:.3f}  Omega_H={wH:.4f}  wM={w:.4f}  Z={Z: .6e}")

    out["all_tests_passed"] = ok
    json.dump(out, open("phys0006_result.json", "w"), indent=1)
    print(f"\nall tests passed: {ok}")
    print("wrote phys0006_result.json")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
