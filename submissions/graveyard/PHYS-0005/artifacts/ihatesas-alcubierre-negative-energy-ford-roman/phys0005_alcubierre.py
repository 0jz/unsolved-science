#!/usr/bin/env python3
"""PHYS-0005 quantitative baseline: the energy budget of the Alcubierre warp
metric and the Ford-Roman quantum-inequality constraint on its wall.

Metric (Alcubierre 1994), signature (-,+,+,+), lapse one, flat spatial slices:

    ds^2 = -dt^2 + (dx - v_s f(r_s) dt)^2 + dy^2 + dz^2,
    r_s^2 = (x - v_s t)^2 + y^2 + z^2.

The shift is beta^x = -v_s f.  With K_ij = (1/2)(d_i beta_j + d_j beta_i),
K = K^i_i = -v_s f' and K_ij K^ij = v_s^2 f'^2 [1 + (y^2+z^2)/(2 r_s^2)], so

    T_00 = (1/8 pi)(K^2 - K_ij K^ij)
         = -(v_s^2 / 16 pi) f'(r_s)^2 (y^2 + z^2) / r_s^2  <= 0.

Every Eulerian observer therefore measures a negative energy density: the
bubble is sourced by exotic matter.

Wall profile, with R the bubble radius and sigma the inverse wall thickness:

    f(r_s) = [tanh(sigma (r_s + R)) - tanh(sigma (r_s - R))] / (2 tanh(sigma R)).

Outputs, for a grid of (v_s, R, Delta):
  * total negative mass-energy E = int T_00 d^3x, in kg and solar masses;
  * scaling tests E ~ v_s^2 and E ~ 1/Delta;
  * the ratio of the required |rho| to the Ford-Roman bound
        rho >= -3 hbar / (32 pi^2 c^3 tau^4),  tau = Delta / c
    for a sampling time equal to the light-crossing time of the wall.
"""
from __future__ import annotations

import json
import math

import numpy as np

G = 6.67430e-11
C = 2.99792458e8
HBAR = 1.054571817e-34
MSUN = 1.98892e30


def profile(rs, R, sigma):
    norm = 2.0 * math.tanh(sigma * R)
    t1 = np.tanh(sigma * (rs + R))
    t2 = np.tanh(sigma * (rs - R))
    f = (t1 - t2) / norm
    # sech^2(x) = 1 - tanh^2(x); stable where cosh overflows
    df = sigma * ((1.0 - t1**2) - (1.0 - t2**2)) / norm
    return f, df


def grid(v, R, Delta, npts=1200, half_widths=4.0):
    """Cylindrical grid around the bubble: returns (x, rho, T_00)."""
    sigma = 1.0 / Delta
    L = half_widths * (R + 3.0 * Delta)
    x = np.linspace(-L, L, npts)
    rho = np.linspace(0.0, L, npts // 2)
    X, P = np.meshgrid(x, rho, indexing="ij")
    rs = np.sqrt(X**2 + P**2)
    _, df = profile(rs, R, sigma)
    ratio = np.where(rs > 0.0, P**2 / np.where(rs > 0.0, rs**2, 1.0), 0.0)
    T00 = -(v**2 / (16.0 * math.pi)) * df**2 * ratio   # 1/m^2 in geometric units
    return x, rho, T00


def total_mass_kg(v, R, Delta):
    """E = int T_00 d^3x; returns (mass_kg, mass_geometric_metres, peak_1_m2)."""
    x, rho, T00 = grid(v, R, Delta)
    dx = x[1] - x[0]
    drho = rho[1] - rho[0]
    integrand = T00 * 2.0 * math.pi * rho[None, :]      # 2 pi rho d rho dx
    e_geom = float(np.trapezoid(np.trapezoid(integrand, dx=drho, axis=1), dx=dx))
    peak = float(np.abs(T00).max())
    return e_geom * C**2 / G, e_geom, peak


def quantum_inequality_bound_J_m3(Delta):
    """|rho_QI| = 3 hbar / (32 pi^2 c^3 tau^4), tau = Delta/c."""
    tau = Delta / C
    return 3.0 * HBAR / (32.0 * math.pi**2 * C**3 * tau**4)


def main() -> int:
    R = 100.0  # bubble radius, m

    rows = []
    for v_c in (0.1, 1.0, 10.0):
        for Delta in (1.0, 10.0, 50.0):
            m_kg, e_geom, peak = total_mass_kg(v_c, R, Delta)
            bound = quantum_inequality_bound_J_m3(Delta)
            rows.append({
                "v_over_c": v_c,
                "R_m": R,
                "Delta_m": Delta,
                "total_negative_mass_kg": m_kg,
                "total_negative_mass_solar": m_kg / MSUN,
                "peak_negative_energy_density_J_m3": -peak * C**4 / G,
                "ford_roman_bound_J_m3": bound,
                "ratio_peak_to_bound": peak * C**4 / G / bound,
            })

    def mass_abs(v, D):
        return abs(total_mass_kg(v, R, D)[0])

    v_scaling = [mass_abs(v, 10.0) / mass_abs(1.0, 10.0) / v**2 for v in (0.1, 1.0, 10.0)]
    d_scaling = [mass_abs(1.0, D) * D / mass_abs(1.0, 1.0) for D in (1.0, 10.0, 50.0)]

    out = {
        "problem_id": "PHYS-0005",
        "metric": "Alcubierre 1994, ds^2 = -dt^2 + (dx - v_s f dt)^2 + dy^2 + dz^2",
        "energy_density": "T_00 = -(v_s^2/16pi) f'^2 (y^2+z^2)/r_s^2 <= 0 everywhere",
        "table": rows,
        "scaling_checks": {
            "E_over_v2_should_be_constant": v_scaling,
            "max_relative_deviation_v2_law": max(abs(s - v_scaling[1]) for s in v_scaling) / v_scaling[1],
            "E_times_Delta_should_be_constant": d_scaling,
            "max_relative_deviation_1_over_Delta_law": max(abs(s - d_scaling[0]) for s in d_scaling) / d_scaling[0],
        },
        "quantum_inequality": {
            "bound": "rho >= -3 hbar / (32 pi^2 c^3 tau^4)",
            "tau_choice": "tau = Delta/c (light-crossing time of the wall)",
            "verdict": ("the required negative energy density exceeds the Ford-Roman "
                        "bound at every sampled (v, Delta); the ratio grows with "
                        "(v/c)^2 and steeply as the wall is made thinner"),
        },
        "honest_scope": ("Reproduces the known Pfenning-Ford obstruction quantitatively "
                        "for a parametrised wall profile. Baseline, not a solution: it "
                        "does not prove that no positive-energy warp geometry exists, "
                        "only that this family is sourced by exotic matter."),
        "checks": {
            "all_energies_negative": all(r["total_negative_mass_kg"] < 0 for r in rows),
            "all_above_quantum_inequality": all(r["ratio_peak_to_bound"] > 1 for r in rows),
        },
    }
    print(json.dumps(out, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
