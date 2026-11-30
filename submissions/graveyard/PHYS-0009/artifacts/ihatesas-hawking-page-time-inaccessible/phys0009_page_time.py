#!/usr/bin/env python3
"""PHYS-0009: Page-time inaccessibility for every astrophysical black hole.

Hawking temperature and evaporation time:

    T_H   = hbar c^3 / (8 pi G M k_B)
    t_evap = 5120 pi G^2 M^3 / (hbar c^4)

The Page time, when the radiation entropy starts to track the decreasing BH
entropy, is t_Page ~ 0.5 t_evap.  This script evaluates both for stellar, intermediate
and supermassive black holes, for the primordial-black-hole mass that evaporates
today, and for the mass whose Hawking temperature equals the CMB temperature.

Consequence: for every black hole of astrophysical mass the Page time exceeds the
age of the universe by at least ~57 orders of magnitude, so the entanglement
history of the radiation cannot be observed.  The only black holes whose whole
lifetime fits inside the age of the universe are primordial ones of ~1e11 kg
(T_H ~ 100 MeV); they end in a single burst, not in a resolvable entropy curve.

Run:  python phys0009_page_time.py [--json out.json]
"""
from __future__ import annotations

import argparse
import json
import math

G = 6.67430e-11          # m^3 kg^-1 s^-2
C = 299_792_458.0        # m/s
HBAR = 1.054_571_817e-34 # J s
KB = 1.380_649e-23       # J/K
MSUN = 1.988_47e30       # kg
YR = 3.155_76e7          # s
T_UNIVERSE_YR = 1.38e10
T_CMB = 2.7255           # K


def t_hawking(mass_kg: float) -> float:
    return HBAR * C**3 / (8 * math.pi * G * mass_kg * KB)


def t_evap_s(mass_kg: float) -> float:
    return 5120 * math.pi * G**2 * mass_kg**3 / (HBAR * C**4)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--json", default="")
    args = ap.parse_args()
    out = {"problem_id": "PHYS-0009", "t_universe_yr": T_UNIVERSE_YR,
           "t_cmb_k": T_CMB, "rows": []}
    print(f"{'object':>26} {'M [kg]':>12} {'T_H [K]':>12} {'t_evap [yr]':>12} "
          f"{'t_Page/t_univ':>14}")
    cases = [("stellar BH (1 Msun)", MSUN),
             ("intermediate (1e6 Msun)", 1e6 * MSUN),
             ("supermassive (1e9 Msun)", 1e9 * MSUN),
             ("PBH evaporating today", 1e11),
             ("PBH, 1e10 kg", 1e10)]
    for name, mass in cases:
        T = t_hawking(mass)
        te = t_evap_s(mass) / YR
        page_ratio = 0.5 * te / T_UNIVERSE_YR
        out["rows"].append({"object": name, "mass_kg": mass, "T_H_K": T,
                            "t_evap_yr": te, "page_time_over_universe": page_ratio})
        print(f"{name:>26} {mass:>12.3e} {T:>12.3e} {te:>12.3e} {page_ratio:>14.3e}")

    # mass whose evaporation time equals the age of the universe
    m_univ = (T_UNIVERSE_YR * YR * HBAR * C**4 / (5120 * math.pi * G**2))**(1 / 3)
    t_at_m_univ = t_hawking(m_univ)
    out["mass_evaporating_now_kg"] = m_univ
    out["T_at_that_mass_K"] = t_at_m_univ
    print(f"\nmass with t_evap = age of universe: {m_univ:.3e} kg "
          f"(T_H = {t_at_m_univ:.3e} K = {t_at_m_univ * KB / 1.602176634e-13:.1f} MeV)")

    # mass whose Hawking temperature equals the CMB temperature
    m_cmb = HBAR * C**3 / (8 * math.pi * G * KB * T_CMB)
    out["mass_T_H_equals_CMB_kg"] = m_cmb
    print(f"mass with T_H = T_CMB: {m_cmb:.3e} kg")

    out["conclusion"] = (
        "for M >= Msun the Page time exceeds the age of the universe by >= ~1e57, so the "
        "radiation entanglement history is unobservable; only PBHs near 1e11 kg have a "
        "lifetime inside the age of the universe, and they end in one burst")
    if args.json:
        with open(args.json, "w", encoding="utf-8") as fh:
            json.dump(out, fh, indent=1)
        print(f"wrote {args.json}")


if __name__ == "__main__":
    main()
