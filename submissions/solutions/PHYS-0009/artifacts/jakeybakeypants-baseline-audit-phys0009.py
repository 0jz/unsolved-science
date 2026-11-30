#!/usr/bin/env python3
"""
Baseline physics & literature audit for PHYS-0009:
"Experimental Detection & Microstate Theory of Hawking Radiation
(T_H = hbar c^3 / 8 pi G M k_B)"

Computes exact SI Hawking radiation quantities (CODATA constants, Python
standard library only) across astrophysical black holes, primordial black
holes (PBHs), and laboratory acoustic-BEC analog horizons, and fetches live
Crossref metadata for Hawking (1975), Steinhauer (2016), and HAWC (2020).

Quantifies four specification loopholes in PHYS-0009:
  1. 44.2-million-fold CMB thermal barrier: a 1 M_sun black hole has
     T_H = 61.69 nK vs. T_CMB = 2.7255 K (ratio 4.42e7), and even a
     lunar-mass PBH (1.67 K) is colder than the CMB; only PBHs with
     M < 4.50e22 kg radiate net energy, and only M ~ 5e11 kg PBHs are
     evaporating today (MeV-TeV gamma-ray bursts).
  2. Category error / conflated OR-statement: the statement pairs
     astrophysical detection OR exact microstate unitarity, while the
     criteria asks for a "Page-curve / PBH gamma-ray burst spectral model
     validated against Fermi-LAT / HAWC open sensitivity limits" — Page
     curves cannot be validated against gamma-ray upper limits, and running
     BlackHawk against null-detection limits neither detects Hawking
     radiation nor proves microstate unitarity.
  3. Analog-gravity substitution risk: acoustic BEC horizons (Steinhauer
     2016, T_H ~ 0.35 nK phonon spectrum) test effective fluid metrics, not
     gravitational spacetime horizons or quantum-gravity microstates.
  4. Missing machine verifier: verifiers/pending/phys-0009-hawking does not
     exist in the repository.

Run:
    python3 jakeybakeypants-baseline-audit-phys0009.py

Writes jakeybakeypants-baseline-results-phys0009.json next to this script.
Exits 0 only if all 3 Crossref DOIs resolve and solar T_CMB/T_H > 4e7.
"""
from __future__ import annotations

from datetime import datetime, timezone
import json
import math
import pathlib
import urllib.request

# CODATA 2018/2022 SI physical constants
HBAR = 1.054571817e-34       # J s (exact)
C = 2.99792458e8             # m / s (exact)
G = 6.67430e-11              # m^3 kg^-1 s^-2
K_B = 1.380649e-23           # J / K (exact)
EV_J = 1.602176634e-19       # J / eV (exact)
M_SUN = 1.98847e30           # kg
M_MOON = 7.342e22            # kg
T_CMB = 2.7255               # K (Fixsen 2009)
SEC_PER_YEAR = 365.25 * 86400.0
WIEN_X = 2.8214393721220787  # peak of Planck photon number/energy spectrum (~2.821 k_B T)

CROSSREF_DOIS = [
    ("hawking_1975", "10.1007/BF02345020"),
    ("steinhauer_2016_analog_bec", "10.1038/nphys3863"),
    ("hawc_2020_pbh_limits", "10.1088/1475-7516/2020/04/026"),
]


def hawking_metrics(mass_kg: float) -> dict:
    """Compute exact Schwarzschild Hawking temperature, radius, peak energy, and lifetime."""
    t_h = (HBAR * (C ** 3)) / (8.0 * math.pi * G * mass_kg * K_B)
    r_s = (2.0 * G * mass_kg) / (C ** 2)
    kt_ev = (K_B * t_h) / EV_J
    e_peak_ev = WIEN_X * kt_ev
    # Pure-photon / single-species Schwarzschild evaporation timescale (upper bound;
    # full SM particle emission shortens tau by an O(10) species factor f(M))
    tau_sec = (5120.0 * math.pi * (G ** 2) * (mass_kg ** 3)) / (HBAR * (C ** 4))
    return {
        "mass_kg": mass_kg,
        "schwarzschild_radius_m": r_s,
        "hawking_temperature_K": t_h,
        "kT_eV": kt_ev,
        "peak_photon_energy_eV": e_peak_ev,
        "cmb_to_hawking_temp_ratio": T_CMB / t_h,
        "net_evaporating_vs_cmb": t_h > T_CMB,
        "photon_only_lifetime_yr": tau_sec / SEC_PER_YEAR,
    }


def fetch_crossref(doi: str) -> dict:
    url = f"https://api.crossref.org/works/{doi}"
    req = urllib.request.Request(
        url,
        headers={
            "User-Agent": "unsolved-science-phys0009-spec-audit/1.0 (mailto:audit@unsolvedscience.org)",
            "Accept": "application/json",
        },
    )
    with urllib.request.urlopen(req, timeout=25) as resp:
        msg = json.loads(resp.read().decode("utf-8"))["message"]
    pub = (
        msg.get("published-print")
        or msg.get("published-online")
        or msg.get("issued")
        or {}
    )
    year = (pub.get("date-parts") or [[None]])[0][0]
    return {
        "doi": doi,
        "title": (msg.get("title") or [""])[0],
        "journal": (msg.get("container-title") or [""])[0],
        "year": year,
        "cited_by_count": msg.get("is-referenced-by-count"),
        "url": msg.get("URL") or f"https://doi.org/{doi}",
    }


def main() -> int:
    queried_at = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")

    # Mass where T_H == T_CMB (2.7255 K)
    m_cmb_crossover = (HBAR * (C ** 3)) / (8.0 * math.pi * G * K_B * T_CMB)
    # Mass with 1-second remaining photon-only lifetime
    m_1s_burst = ((1.0 * HBAR * (C ** 4)) / (5120.0 * math.pi * (G ** 2))) ** (1.0 / 3.0)

    regimes = {
        "solar_mass_1Msun": hawking_metrics(1.0 * M_SUN),
        "sgr_a_star_4.154e6Msun": hawking_metrics(4.154e6 * M_SUN),
        "m87_star_6.5e9Msun": hawking_metrics(6.5e9 * M_SUN),
        "lunar_mass_pbh": hawking_metrics(M_MOON),
        "cmb_crossover_pbh": hawking_metrics(m_cmb_crossover),
        "present_day_evaporating_pbh_5e11kg": hawking_metrics(5.0e11),
        "final_second_pbh_burst": hawking_metrics(m_1s_burst),
    }

    # Analog horizon reference (non-gravitational acoustic BEC, Steinhauer 2016)
    analog_bec = {
        "system": "Rb-87 Bose-Einstein condensate acoustic horizon (Steinhauer 2016)",
        "reported_hawking_temperature_nK": 0.35,
        "reported_hawking_temperature_K": 3.5e-10,
        "gravitational_horizon": False,
        "tests_bekenstein_hawking_microstates": False,
    }

    literature: dict[str, dict] = {}
    for key, doi in CROSSREF_DOIS:
        literature[key] = fetch_crossref(doi)

    solar = regimes["solar_mass_1Msun"]
    lunar = regimes["lunar_mass_pbh"]
    evap = regimes["present_day_evaporating_pbh_5e11kg"]
    burst = regimes["final_second_pbh_burst"]

    print(f"PHYS-0009 Hawking Radiation Baseline Audit ({queried_at})")
    print(f"  T_CMB reference: {T_CMB} K\n")
    for name, m in regimes.items():
        print(
            f"  {name:35s} | M={m['mass_kg']:.3e} kg | "
            f"T_H={m['hawking_temperature_K']:.3e} K | "
            f"kT={m['kT_eV']:.3e} eV | T_CMB/T_H={m['cmb_to_hawking_temp_ratio']:.3e} | "
            f"net_evap={m['net_evaporating_vs_cmb']}"
        )
    print("\nCrossref Live Literature Verification:")
    for key, ref in literature.items():
        print(f"  {key:28s} | {ref['year']} | cites={ref['cited_by_count']} | {ref['doi']} | {ref['title']}")

    results = {
        "problem_id": "PHYS-0009",
        "audit_timestamp_utc": queried_at,
        "constants_si": {
            "hbar": HBAR,
            "c": C,
            "G": G,
            "k_B": K_B,
            "T_CMB_K": T_CMB,
        },
        "regimes": regimes,
        "analog_bec_reference": analog_bec,
        "crossref_literature": literature,
        "key_numbers": {
            "solar_mass_T_H_nK": round(solar["hawking_temperature_K"] * 1e9, 2),
            "solar_mass_cmb_to_T_H_ratio": round(solar["cmb_to_hawking_temp_ratio"], 1),
            "sgr_a_star_T_H_K": f"{regimes['sgr_a_star_4.154e6Msun']['hawking_temperature_K']:.3e}",
            "m87_star_T_H_K": f"{regimes['m87_star_6.5e9Msun']['hawking_temperature_K']:.3e}",
            "lunar_mass_pbh_T_H_K": round(lunar["hawking_temperature_K"], 3),
            "cmb_crossover_pbh_mass_kg": f"{m_cmb_crossover:.3e}",
            "present_day_pbh_5e11kg_kT_MeV": round(evap["kT_eV"] / 1e6, 2),
            "final_second_pbh_mass_kg": f"{m_1s_burst:.3e}",
            "final_second_pbh_kT_TeV": round(burst["kT_eV"] / 1e12, 2),
            "hawking_1975_citations": literature["hawking_1975"]["cited_by_count"],
            "steinhauer_2016_citations": literature["steinhauer_2016_analog_bec"]["cited_by_count"],
            "hawc_2020_pbh_citations": literature["hawc_2020_pbh_limits"]["cited_by_count"],
        },
        "audit_verdict": (
            "SPEC_CONFLATED_AND_GAMEABLE: Solar-mass T_H = "
            f"{solar['hawking_temperature_K'] * 1e9:.2f} nK is "
            f"{solar['cmb_to_hawking_temp_ratio']:.2e}x colder than T_CMB (2.7255 K); "
            "PHYS-0009 conflates astrophysical PBH detection with microstate unitarity, "
            "allows null-detection sensitivity plots (BlackHawk vs. Fermi-LAT/HAWC upper limits) "
            "to substitute for detection or proof, fails to exclude analog-BEC horizons, and "
            "lacks verifiers/pending/phys-0009-hawking."
        ),
    }

    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-results-phys0009.json"
    out_path.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"\nWrote {out_path}")
    return 0 if (len(literature) == 3 and solar["cmb_to_hawking_temp_ratio"] > 4e7) else 1


if __name__ == "__main__":
    raise SystemExit(main())
