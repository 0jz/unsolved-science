#!/usr/bin/env python3
"""PHYS-0005 - exact energy conditions for the Alcubierre warp-drive class.

Metric family (Alcubierre 1994; arbitrary shape f(x,y,z), arbitrary speed v):

    ds^2 = -dt^2 + (dx - v f dt)^2 + dy^2 + dz^2
         => g_tt = -1 + v^2 f^2, g_tx = -v f, g_ij = delta_ij   (flat slices)

Curvature comes from sympy.diffgeom, which is self-tested here on
Schwarzschild (must be Ricci-flat) before any physics is reported.

The script computes, in closed form:
  * G_{mu nu} and the Ricci scalar,
  * 8*pi*T^{00}, the coordinate energy density (what Alcubierre's paper quotes),
  * 8*pi*T_{mu nu} n^mu n^nu, the energy density seen by Eulerian observers,
  * 8*pi*T_{mu nu} k^mu k^nu for the two null directions k_- and k_+ that lie
    in the (t,x) plane, which is what the null energy condition constrains.
"""
from __future__ import annotations

import json
import sys
from functools import reduce

import sympy as sp
from sympy import Function, Symbol, simplify
from sympy.diffgeom import (CoordSystem, Manifold, Patch, TensorProduct,
                            metric_to_Ricci_components)


def schwarzschild_selftest() -> bool:
    m, p = Manifold("M", 4), Patch("P", Manifold("M2", 4))
    t, r, th, ph = [Symbol(s, real=True) for s in ("t", "r", "th", "ph")]
    c = CoordSystem("cs", p, [t, r, th, ph])
    d = c.base_oneforms()
    Ms = Symbol("Ms", positive=True)
    fr = 1 - 2 * Ms / r
    mat = [[-fr, 0, 0, 0], [0, 1 / fr, 0, 0],
           [0, 0, r**2, 0], [0, 0, 0, r**2 * sp.sin(th) ** 2]]
    g = sum(mat[i][j] * TensorProduct(d[i], d[j]) for i in range(4) for j in range(4))
    R = metric_to_Ricci_components(g)
    worst = max(abs(simplify(R[i, j])) for i in range(4) for j in range(4))
    print(f"[selftest] Schwarzschild max|R_munu| = {worst}  (must be 0)")
    return worst == 0


def main():
    if not schwarzschild_selftest():
        print("curvature engine failed self-test", file=sys.stderr)
        return 1

    p = Patch("P", Manifold("M", 4))
    ts, xs, ys, zs = [Symbol(s, real=True) for s in ("t", "x", "y", "z")]
    c = CoordSystem("cart", p, [ts, xs, ys, zs])
    t, x, y, z = c.coord_functions()
    d = c.base_oneforms()
    v = Symbol("v", real=True)
    f = Function("f")
    F = f(x, y, z)

    mat = [[-1 + v**2 * F**2, -v * F, 0, 0],
           [-v * F, 1, 0, 0],
           [0, 0, 1, 0],
           [0, 0, 0, 1]]
    g = sum(mat[i][j] * TensorProduct(d[i], d[j]) for i in range(4) for j in range(4))

    Rmn = metric_to_Ricci_components(g)
    Rmn = sp.Matrix(4, 4, lambda i, j: Rmn[i, j])
    ginv = sp.Matrix(mat).inv()
    Rs = simplify(sum(ginv[i, j] * Rmn[i, j] for i in range(4) for j in range(4)))
    G = sp.Matrix(4, 4, lambda i, j: simplify(Rmn[i, j] - mat[i][j] * Rs / 2))

    print("\nRicci scalar R =", sp.factor(Rs))
    for (i, j) in [(0, 0), (0, 1), (1, 1), (2, 2)]:
        print(f"G_{i}{j} =", sp.factor(simplify(G[i, j])))

    # coordinate T^00
    T00 = simplify(sum(ginv[0, a] * ginv[0, b] * G[a, b] for a in range(4) for b in range(4)))
    # Eulerian observer comoving with the bubble: n^mu = (1, v f, 0, 0)
    n = sp.Matrix([1, v * F, 0, 0])
    rho_e = simplify((n.T * G * n)[0, 0])
    # null directions in the (t,x) plane: k = (1, v f +- 1, 0, 0)
    ks = {"k_minus": sp.Matrix([1, v * F - 1, 0, 0]),
          "k_plus": sp.Matrix([1, v * F + 1, 0, 0])}
    nec = {name: simplify((k.T * G * k)[0, 0]) for name, k in ks.items()}

    print("\n8*pi*T^00 (coordinate) =", sp.factor(T00))
    print("8*pi*T_nn (Eulerian)   =", sp.factor(rho_e))
    for name, val in nec.items():
        print(f"8*pi*T(k{name}) =", sp.factor(val))

    # energy-condition classification at a point where f = 1, grad f = 0 (interior)
    # and where grad f != 0 (wall)
    out = {
        "problem_id": "PHYS-0005",
        "engine": "sympy.diffgeom (Schwarzschild self-test: Ricci-flat)",
        "metric": "ds^2 = -dt^2 + (dx - v f(x,y,z) dt)^2 + dy^2 + dz^2",
        "Ricci_scalar": str(sp.factor(Rs)),
        "G_tt": str(sp.factor(simplify(G[0, 0]))),
        "G_tx": str(sp.factor(simplify(G[0, 1]))),
        "G_xx": str(sp.factor(simplify(G[1, 1]))),
        "T00_times_8pi": str(sp.factor(T00)),
        "T_nn_times_8pi": str(sp.factor(rho_e)),
        "T_kminus_times_8pi": str(sp.factor(nec["k_minus"])),
        "T_kplus_times_8pi": str(sp.factor(nec["k_plus"])),
    }
    json.dump(out, open("phys0005_exact.json", "w"), indent=1)
    print("\nwrote phys0005_exact.json")
    return 0


if __name__ == "__main__":
    sys.exit(main())
