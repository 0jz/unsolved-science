#!/usr/bin/env python3
"""PHYS-0007: why ideal MHD cannot contain the Greenwald density limit.

Claim 1 (exact symmetry).  Ideal MHD equilibria are

    grad p = J x B,   J = curl B / mu0,   div B = 0,   p = n k_B (T_e + T_i).

Under n -> lambda n and T_e + T_i -> (T_e + T_i)/lambda the pressure p and every
field are unchanged, so every ideal-MHD equilibrium is compatible with every
density.  Ideal MHD therefore has no density scale, and no equilibrium or
stability analysis built on it alone can produce a density limit.

Claim 2 (scaling mismatch).  A limit that does come from a 0-D power balance is
set by radiation: P_rad = n^2 L(T) V = P_heat, hence n ~ sqrt(P_heat/(L V)).
For a tokamak V ~ a^2 R, so at fixed heating power n_rad ~ a^-3/2 R^-1/2, while
the Greenwald scaling is n_G ~ I_p/a^2 and, at fixed safety factor q95,
I_p ~ a B, i.e. n_G ~ B/a.  The two scalings disagree in both the minor radius
and the field: no choice of L(T) turns the radiative balance into I_p/(pi a^2).

This script evaluates the exponent table and the density ratio for a reference
tokamak, to show how far apart the two limits are.

Run:  python phys0007_greenwald_scaling.py [--json out.json]
"""
from __future__ import annotations

import argparse
import json

# reference tokamak, roughly DIII-D-like
A_REF = 0.67      # minor radius [m]
R_REF = 1.67      # major radius [m]
B_REF = 2.1       # toroidal field [T]
IP_REF = 1.5e6    # plasma current [A]
Q95 = 3.5


def greenwald_density(ip_ma: float, a_m: float) -> float:
    """Line-averaged Greenwald density in 1e20 m^-3 (practical units)."""
    return ip_ma / (3.141592653589793 * a_m**2)


def radiation_limited_density(p_heat_w: float, a_m: float, r_m: float,
                              f_rad: float, coef: float = 1.0) -> float:
    """n from n^2 * coef * V = P_heat / f_rad, in 1e20 m^-3.

    coef bundles the cooling function and the unit conversion; only the scaling
    is used, so coef = 1 is a normalisation, not a physical claim.
    """
    volume = 2 * 3.141592653589793**2 * a_m**2 * r_m
    n_si = (p_heat_w / (f_rad * coef * volume))**0.5
    return n_si / 1e20


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--json", default="")
    args = ap.parse_args()
    out = {"problem_id": "PHYS-0007",

           "invariance": "n -> lambda n, T -> T/lambda leaves p and all MHD fields unchanged",
           "exponents": {"greenwald": {"a": -2, "B": 1, "I_p": 1},
                          "radiative_0d": {"a": -1.5, "R": -0.5, "P": 0.5}}}
    print("ideal-MHD invariance: (n, T) -> (lambda n, T/lambda) leaves p = n k_B T and")
    print("all fields unchanged, so ideal MHD admits every density at fixed equilibrium.\n")

    print("scaling exponents")
    print("  Greenwald      n_G ~ I_p / a^2      ~ B / a      at fixed q95")
    print("  radiative 0-D  n   ~ sqrt(P/(L V))  ~ a^-3/2 R^-1/2  at fixed P\n")

    # the two limits normalised to the reference machine: only scaling is claimed
    rows = []
    for a in (0.4, 0.67, 1.0, 1.3):
        ip = IP_REF * (a / A_REF)          # fixed q95 and B: I_p ~ a B
        n_g = greenwald_density(ip / 1e6, a)
        n_g_ref = greenwald_density(IP_REF / 1e6, A_REF)
        # radiative balance at fixed heating power: n ~ a^-3/2 R^-1/2
        rel_rad = (a / A_REF)**-1.5 * (R_REF * a / A_REF / R_REF)**-0.5
        rows.append({"a_m": a, "I_p_MA": ip / 1e6,
                     "n_G_over_reference": n_g / n_g_ref,
                     "n_rad_over_reference": rel_rad,
                     "ratio_scaling": n_g / n_g_ref / rel_rad})
        print(f"a = {a:.2f} m: I_p = {ip / 1e6:.2f} MA, n_G/n_G(ref) = {n_g / n_g_ref:.3f}, "
              f"n_rad/n_rad(ref) = {rel_rad:.3f}, their ratio = {n_g / n_g_ref / rel_rad:.3f}")
    out["reference_rows"] = rows

    # how the ratio scales: (B/a) / (a^-3/2 R^-1/2) = B R^1/2 a^1/2
    print("\nn_G/n_rad ~ B R^(1/2) a^(1/2): the ratio is not constant, so a single")
    print("radiative balance cannot reproduce the Greenwald boundary.")
    out["ratio_scaling"] = "n_G/n_rad ~ B * R^(1/2) * a^(1/2)"
    out["conclusion"] = ("ideal MHD has no density scale (exact rescaling symmetry), and a "
                         "0-D radiative balance gives a different exponent in a and B than "
                         "I_p/(pi a^2); the Greenwald limit is not a first-principles MHD threshold")
    if args.json:
        with open(args.json, "w", encoding="utf-8") as fh:
            json.dump(out, fh, indent=1)
        print(f"wrote {args.json}")


if __name__ == "__main__":
    main()
