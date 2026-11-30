#!/usr/bin/env python3
"""Reproduce the sharp finite-wall Alcubierre energy bound.

Units are G = c = 1.  For the spherical Alcubierre shape f(r), the exact
Eulerian density already verified for the full four-dimensional metric is

    rho = -v^2/(32*pi) * (f_y^2 + f_z^2).

Angular integration gives E = -(v^2/12) * I, where
I = integral_R^S r^2 f'(r)^2 dr.  This script verifies the sharp weighted
Dirichlet bound I >= R*S/(S-R), its equality profile, the strictness for a
globally C1 compact wall, and an explicit C1 approximating sequence.
"""

from __future__ import annotations

import json
import math
from pathlib import Path

import sympy as sp


def require_zero(expr: sp.Expr, label: str) -> None:
    residual = sp.simplify(expr)
    if residual != 0:
        raise AssertionError(f"{label}: residual is {residual}")


def main() -> None:
    r, R, S, eps, v = sp.symbols("r R S eps v", positive=True)
    Delta = S - R
    C = R * S / Delta

    # The unique equality profile in the absolutely-continuous class.
    f_star = sp.simplify(C * (1 / r - 1 / S))
    require_zero(f_star.subs(r, R) - 1, "f_star(R)=1")
    require_zero(f_star.subs(r, S), "f_star(S)=0")
    require_zero(sp.diff(f_star, r) + C / r**2, "f_star'=-C/r^2")

    reciprocal_weight = sp.integrate(r**-2, (r, R, S))
    require_zero(reciprocal_weight - Delta / (R * S), "weight integral")
    I_star = sp.integrate(r**2 * sp.diff(f_star, r) ** 2, (r, R, S))
    require_zero(I_star - C, "sharp Dirichlet constant")

    # Exact square completion behind the proof:
    # integral r^2 (f' + C/r^2)^2 = I - C, because integral f' = -1.
    I = sp.symbols("I", real=True)
    square_completion = I - 2 * C + C**2 * reciprocal_weight
    require_zero(square_completion - (I - C), "square completion")

    # Angular factor: integral sin^2(theta) dOmega = 8*pi/3.
    theta, phi = sp.symbols("theta phi", real=True)
    angular = sp.integrate(
        sp.sin(theta) ** 2 * sp.sin(theta),
        (theta, 0, sp.pi),
        (phi, 0, 2 * sp.pi),
    )
    require_zero(angular - 8 * sp.pi / 3, "angular integral")
    E_sharp = sp.simplify(-v**2 * angular * I_star / (32 * sp.pi))
    require_zero(E_sharp + v**2 * C / 12, "energy constant")

    # Explicit globally C1 approximants.  Their derivative is
    # -C_eps*w_eps/r^2, where w_eps ramps linearly from 0 to 1 at each
    # interface.  Normalization enforces f(R)=1 and f(S)=0.
    w_left = (r - R) / eps
    w_right = (S - r) / eps
    A1 = (
        sp.integrate(w_left / r**2, (r, R, R + eps))
        + sp.integrate(r**-2, (r, R + eps, S - eps))
        + sp.integrate(w_right / r**2, (r, S - eps, S))
    )
    A2 = (
        sp.integrate(w_left**2 / r**2, (r, R, R + eps))
        + sp.integrate(r**-2, (r, R + eps, S - eps))
        + sp.integrate(w_right**2 / r**2, (r, S - eps, S))
    )
    I_eps = sp.simplify(A2 / A1**2)
    require_zero(sp.limit(I_eps, eps, 0, dir="+") - C, "C1 sharpness limit")

    # High-precision numerical checks for a 100 m core and 10 m wall.
    numeric_rows = []
    for eps_m in (1.0, 0.2, 0.05, 0.01):
        if not (0 < eps_m < 5.0):
            raise AssertionError("epsilon must leave a nonempty central wall interval")
        val = float(sp.N(I_eps.subs({R: 100, S: 110, eps: eps_m}), 40))
        bound = 1100.0
        if not val > bound:
            raise AssertionError(f"strict smooth bound failed for eps={eps_m}: {val}")
        numeric_rows.append(
            {
                "epsilon_m": eps_m,
                "dirichlet_integral_m": val,
                "sharp_infimum_m": bound,
                "ratio_to_infimum": val / bound,
            }
        )

    c = 299_792_458.0
    G = 6.67430e-11
    core_m = 100.0
    wall_m = 10.0
    outer_m = core_m + wall_m
    geometric_bound_m = core_m * outer_m / (12.0 * wall_m)
    energy_j = geometric_bound_m * c**4 / G
    mass_kg = geometric_bound_m * c**2 / G

    result = {
        "problem_id": "PHYS-0005",
        "metric": "ds^2=-dt^2+(dx-v*f(r)*dt)^2+dy^2+dz^2",
        "assumptions": {
            "shape": "spherical radial f(r)",
            "core": "f(r)=1 for r<=R",
            "exterior": "f(r)=0 for r>=S=R+Delta",
            "regularity_for_strict_bound": "globally C1 (the spacetime criterion itself asks for C2)",
        },
        "verified_identities": {
            "angular_factor": "integral sin^2(theta) dOmega = 8*pi/3",
            "total_energy": "E=-(v^2/12)*integral_R^S r^2*f'(r)^2 dr",
            "sharp_dirichlet_bound": "integral_R^S r^2*f'(r)^2 dr >= R*S/(S-R)",
            "equality_profile": "f_*(r)=R*(S-r)/((S-R)*r)",
            "smooth_compact_wall": "strict inequality; equality profile has nonzero one-sided derivatives at R and S",
            "sharp_smooth_infimum": "R*S/(S-R), approached by the explicit C1 ramped-derivative family",
            "negative_energy_magnitude": "-E > v^2*R*S/(12*Delta) for v!=0 and every globally C1 compact wall",
        },
        "example_R100m_Delta10m_vc": {
            "signed_total_energy_bound_geometric_m": -geometric_bound_m,
            "negative_energy_magnitude_strictly_greater_joule": energy_j,
            "mass_equivalent_strictly_greater_kg": mass_kg,
        },
        "smooth_approximants": numeric_rows,
        "checks": {
            "symbolic_residuals_zero": True,
            "C1_approximants_strict": True,
            "C1_approximants_converge_to_sharp_infimum": True,
        },
    }

    out = Path(__file__).with_name("phys0005_sharp_wall_results.json")
    out.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(result, indent=2))
    print(f"wrote {out}")


if __name__ == "__main__":
    main()
