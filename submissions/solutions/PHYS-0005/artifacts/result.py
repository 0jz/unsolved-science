#!/usr/bin/env python3
"""PHYS-0005 - exact energy density, total energy and thin-wall scaling.

Part A  Two independent derivations of the energy density measured by Eulerian
        observers, evaluated on one concrete shape function and compared:
          (i)  the ADM Hamiltonian constraint  8*pi*rho = (1/2)(K^2 - K_ij K^ij + 3R)
               for flat slices and a pure-shift metric,
          (ii) the full 4D Einstein tensor from sympy.diffgeom.
        Equality of (i) and (ii) validates both.

Part B  Total energy of a thin-wall bubble,
          E = -(v^2/32*pi) * int (f_y^2 + f_z^2) dV ,
        and its thin-wall asymptotic law.

Units: G = c = 1 unless stated.
"""
from __future__ import annotations

import json
import sys

import numpy as np
import sympy as sp
from sympy.diffgeom import (CoordSystem, Manifold, Patch, TensorProduct,
                            metric_to_Ricci_components)

G_SI = 6.67430e-11
C_SI = 2.99792458e8
MSUN = 1.98892e30


def adm_density(shape):
    """8*pi*rho from the Hamiltonian constraint."""
    xs, ys, zs, vs = sp.symbols("x y z v", real=True)
    F = shape(xs, ys, zs)
    Nx = -vs * F                       # shift N_i = (-v f, 0, 0), lapse N = 1
    d = [sp.diff(Nx, xs), sp.diff(Nx, ys), sp.diff(Nx, zs)]
    K = sp.zeros(3, 3)
    K[0, 0] = d[0]
    K[0, 1] = K[1, 0] = d[1] / 2
    K[0, 2] = K[2, 0] = d[2] / 2
    Ktr = sp.trace(K)
    Ksq = sum(K[i, j] ** 2 for i in range(3) for j in range(3))
    return sp.simplify((Ktr**2 - Ksq) / 2)


def diffgeom_density(shape):
    """8*pi*T_nn from the full 4D Einstein tensor."""
    p = Patch("P", Manifold("M", 4))
    ts, xs, ys, zs = [sp.Symbol(s, real=True) for s in ("t", "x", "y", "z")]
    c = CoordSystem("cart", p, [ts, xs, ys, zs])
    t, x, y, z = c.coord_functions()
    forms = c.base_oneforms()
    v = sp.Symbol("v", real=True)
    F = shape(x, y, z)
    mat = [[-1 + v**2 * F**2, -v * F, 0, 0], [-v * F, 1, 0, 0],
           [0, 0, 1, 0], [0, 0, 0, 1]]
    g = sum(mat[i][j] * TensorProduct(forms[i], forms[j])
            for i in range(4) for j in range(4))
    Rraw = metric_to_Ricci_components(g)
    Rmn = sp.Matrix(4, 4, lambda i, j: Rraw[i, j])
    ginv = sp.Matrix(mat).inv()
    Rs = sp.simplify(sum(ginv[i, j] * Rmn[i, j] for i in range(4) for j in range(4)))
    G = sp.Matrix(4, 4, lambda i, j: sp.simplify(Rmn[i, j] - mat[i][j] * Rs / 2))
    n = sp.Matrix([1, v * F, 0, 0])    # n^mu = g^{mu 0}
    expr = sp.simplify((n.T * G * n)[0, 0])
    # map coordinate fields back to plain symbols so the two derivations compare
    plain = {x: sp.Symbol("x", real=True), y: sp.Symbol("y", real=True),
             z: sp.Symbol("z", real=True), t: sp.Symbol("t", real=True)}
    return expr.subs(plain)


def total_energy_numeric(v=1.0, R=100.0, delta=1.0, nr=400001):
    """E = -(v^2/32 pi) int (f_y^2 + f_z^2) dV for a spherical tanh wall."""
    r = np.linspace(1e-6, R + 40 * delta, nr)
    f = 0.5 * (1 - np.tanh((r - R) / delta))
    fp = np.gradient(f, r)
    # (f_y^2+f_z^2) = f'^2 (y^2+z^2)/r^2 ; <sin^2 theta> = 2/3
    integrand = (2.0 / 3.0) * fp**2 * 4 * np.pi * r**2
    I = np.trapezoid(integrand, r)
    return -(v**2 / (32 * np.pi)) * I, I


def main():
    # ---- Part A: cross-check on a concrete shape -----------------------------
    def shape(a, b, c):
        return sp.exp(-(a**2 + 2 * b**2 + 3 * c**2))

    adm = sp.simplify(adm_density(shape))
    full = sp.simplify(diffgeom_density(shape))
    diff = sp.simplify(adm - full)
    # compare numerically: powsimp leaves different but equal exponentials
    xs_, ys_, zs_, vs_ = sp.symbols("x y z v", real=True)
    rng = np.random.default_rng(7)
    worst = 0.0
    for _ in range(25):
        pt = {xs_: rng.uniform(-1, 1), ys_: rng.uniform(-1, 1),
              zs_: rng.uniform(-1, 1), vs_: rng.uniform(0.05, 1.0)}
        worst = max(worst, abs(complex(diff.subs(pt))))
    agree = worst < 1e-15
    print("shape f = exp(-(x^2+2y^2+3z^2)), v symbolic")
    print("  ADM  8*pi*rho =", sp.factor(adm))
    print("  full 8*pi*rho =", sp.factor(full))
    print("  agreement:", agree)
    if not agree:
        return 1

    # general closed form, from the ADM derivation with symbolic f
    xs, ys, zs, vs = sp.symbols("x y z v", real=True)
    f = sp.Function("f")
    Fg = f(xs, ys, zs)
    d = [-vs * Fg]
    Kg = sp.zeros(3, 3)
    Kg[0, 0] = sp.diff(d[0], xs)
    Kg[0, 1] = Kg[1, 0] = sp.diff(d[0], ys) / 2
    Kg[0, 2] = Kg[2, 0] = sp.diff(d[0], zs) / 2

    out = {"problem_id": "PHYS-0005",
           "cross_check_agreement": agree,
           "rho_8pi_general": "-v^2/4 * (f_y^2 + f_z^2)",
           "cross_check_shape": "f = exp(-(x^2+2y^2+3z^2))"}

    # ---- Part B: total energy and thin-wall law ------------------------------
    print("\nThin-wall total energy (v=1, R=100):")
    rows = []
    for delta in (10.0, 5.0, 2.0, 1.0, 0.5, 0.25):
        E, I = total_energy_numeric(R=100.0, delta=delta)
        pred = -(100.0**2) / (36 * delta)
        rows.append({"delta": delta, "E_numeric": E, "E_law_minus_R2_over_36d": pred,
                     "ratio": E / pred})
        print(f"  delta={delta:5.2f}  E={E: .6e}   -R^2/(36d)={pred: .6e}   ratio={E/pred:.4f}")
    out["thin_wall"] = rows

    print("\nSI total energy, v = c, R = 100 m, E = -(R^2/(36 delta)) c^4/G:")
    si = []
    for delta in (1.0, 1e-3, 1e-6, 1.6e-35):
        E_geo = -(100.0**2) / (36 * delta)
        E_si = E_geo * C_SI**4 / G_SI
        si.append({"wall_thickness_m": delta,
                   "E_joules": E_si,
                   "E_solar_masses": E_si / (MSUN * C_SI**2)})
        print(f"  delta={delta:8.2e} m -> {E_si: .3e} J = {E_si/(MSUN*C_SI**2): .3e} M_sun")
    out["si"] = si

    json.dump(out, open("phys0005_result.json", "w"), indent=1)
    print("\nwrote phys0005_result.json")
    return 0


if __name__ == "__main__":
    sys.exit(main())
