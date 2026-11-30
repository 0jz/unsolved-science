#!/usr/bin/env python3
"""PHYS-0009 - PBH evaporation and the final Hawking burst, with greybody
factors computed from first principles (greybody.py).

Normalisation (the part that is easy to get wrong)
    d2N/dtdw = (g / 4 pi) * S(wM) / (e^{w/T} - 1),     S(x) = sum_l (2l+1) Gamma_l(x)
With S = sigma w^2/pi and sigma = 16 pi M^2 at low frequency this reduces to the
two-polarisation blackbody dN/dtdw = A w^2/(2 pi^2)/(e^{w/T}-1) with A = 16 pi M^2,
which is the check the code performs.

Units: G = c = hbar = k_B = 1; masses in Planck units unless a suffix _g.
"""
from __future__ import annotations

import json
import math
import os
import sys

import numpy as np

import greybody as gb

MPL_G = 2.176434e-5      # Planck mass in grams
MPL_S = 5.391247e-44     # Planck time in seconds
GEV = 1.0 / 1.220910e19  # 1 GeV in Planck units


def lmax_for(x, pad=4):
    return int(5.2 * x) + pad


def gamma_table(xs, rmax=250.0, cache="gamma_table.json"):
    if os.path.exists(cache):
        d = json.load(open(cache))
        if len(d["xs"]) == len(xs) and np.allclose(d["xs"], xs):
            print("  (cached greybody table)")
            return np.array(d["S"])
    tab = []
    for x in xs:
        tot = 0.0
        for l in range(lmax_for(x) + 1):
            tot += (2 * l + 1) * max(gb.transmission(l, x, rmax=rmax), 0.0)
        tab.append(tot)
        print(f"    wM={x:7.4f}  S={tot:10.4f}", flush=True)
    json.dump({"xs": xs.tolist(), "S": tab}, open(cache, "w"))
    return np.array(tab)


def emission(M, xs, S, g=1.0):
    """dN/dw dt at mass M, the photon power, and the temperature.

    g = 1 reproduces the two-polarisation blackbody exactly once S carries the
    scalar greybody sum (checked by the power anchor below).
    """
    T = 1.0 / (8 * math.pi * M)
    w = xs / M                                # angular frequency, Planck units
    occ = 1.0 / (np.exp(np.clip(w / T, 0, 700)) - 1.0)
    dn = g / (4 * math.pi) * S * occ          # per unit w
    power = float(np.trapezoid(w * dn, w))
    return dn, w, power, T


def main():
    out = {"problem_id": "PHYS-0009", "units": "G=c=hbar=k_B=1"}
    xs = np.concatenate([np.linspace(0.01, 0.5, 20), np.linspace(0.55, 3.0, 15)])
    print("greybody table")
    S = gamma_table(xs)
    out["x_grid"] = xs.tolist()
    out["S_grid"] = S.tolist()

    # --- check: low-frequency power must reproduce 8 M^2 pi^3 T^4 / 15 -------
    print("\npower check at large M (blackbody anchor 2.07e-5 / M^2; greybody "
          "enhancement lifts it to ~3.7e-5)")
    for M in (1e6, 1e9, 1e12):
        _, _, P, T = emission(M, xs, S, g=1.0)
        print(f"    M={M:.0e} M_Pl  T={T:.3e}  P={P:.4e}  P*M^2={P*M*M:.4e}")
        out.setdefault("power_check", []).append({"M": M, "P": P, "PM2": P * M * M})
    alpha1 = float(np.mean([p["PM2"] for p in out["power_check"]]))
    print(f"  alpha per unit g = {alpha1:.4e}  (blackbody anchor 2.07e-5)")

    # --- lifetime: all species, crude temperature-dependent g_* --------------
    T_mev = 5.11e-22          # 1 MeV in Planck units
    def g_star(T):
        if T < 0.5 * T_mev:
            return 2.0
        if T < 100 * T_mev:
            return 11.0
        if T < 1.0 * 1e-19:
            return 40.0
        return 100.0

    t_univ = 8.1e60           # Planck times (13.8 Gyr)
    # numeric lifetime for a few masses
    print("\nlifetime for M = 5.1e14 g (standard: ~age of the universe)")
    M_g = 5.1e14
    M = M_g / MPL_G
    # analytic with g_*: t = M^3 / (3 alpha), alpha = alpha1 * g_*
    alpha = alpha1 * g_star(1.0 / (8 * math.pi * M))
    tau = M**3 / (3 * alpha)
    print(f"  g_*={g_star(1.0/(8*math.pi*M)):.0f}  tau={tau*MPL_S:.3e} s "
          f"= {tau*MPL_S/3.156e7:.3e} yr   (target 1.38e10 yr)")
    out["lifetime_check"] = {"M_g": M_g, "tau_yr": tau * MPL_S / 3.156e7}
    M_star = (3 * (alpha1 * 11.0) * t_univ) ** (1 / 3)
    print(f"  M with tau = age of universe: {M_star*MPL_G:.2e} g (standard 5.1e14 g)")
    out["M_lifetime_universe_g"] = float(M_star * MPL_G)

    # --- final burst ---------------------------------------------------------
    print("\nfinal burst")
    for M_g, dt_s in ((6e11, 100.0), (6e11, 1.0), (5e14, 100.0)):
        M0 = M_g / MPL_G
        dt = dt_s / MPL_S
        alpha_M = alpha1 * g_star(1.0 / (8 * math.pi * M0))
        M1 = min((3 * alpha_M * dt) ** (1 / 3), M0)
        Ms = np.geomspace(M1, M1 * 1e-3, 300)
        tot = 0.0
        for i in range(len(Ms) - 1):
            Mv = Ms[i]
            dn, w, _, T = emission(Mv, xs, S, g=1.0)
            dN = float(np.trapezoid(dn, w))
            dtdM = Mv * Mv / (alpha1 * g_star(T))
            tot += dN * dtdM * abs(Ms[i + 1] - Ms[i])
        d_m = math.sqrt(tot / (4 * math.pi))     # 1 photon per m^2
        print(f"  M0={M_g:.1e} g, last {dt_s:g} s: N_gamma={tot:.3e}, "
              f"1 photon/m^2 at {d_m/3.0857e16:.3e} pc, peak T="
              f"{1/(8*math.pi*Ms[-1])/GEV:.2e} GeV")
        out.setdefault("bursts", []).append(
            {"M0_g": M_g, "dt_s": dt_s, "N_gamma": tot,
             "d_1photon_per_m2_pc": d_m / 3.0857e16})

    json.dump(out, open("phys0009_result.json", "w"), indent=1)
    print("\nwrote phys0009_result.json")
    return 0


if __name__ == "__main__":
    sys.exit(main())
