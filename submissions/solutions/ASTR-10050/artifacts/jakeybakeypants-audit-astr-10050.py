#!/usr/bin/env python3.12
"""Zero-dependency spec-audit script for ASTR-10050 (Hawking thermal radiation).

Checks:
1. Catalog inspection in web/data/shards/physical-sciences.json:
   - Verifies verbatim sentence duplication between ASTR-10050 and PHYS-10008
     (with ASTR-10049 already reduced to PHYS-10008), plus nonexistent
     verifiers/pending/astr-10050.
2. Live Crossref DOI verification for Hawking (1974, 1975), Page (1993),
   Steinhauer (2016 analogue BEC), and Carr et al. (2021 PBH constraints).
3. Exact CODATA SI Hawking thermodynamics across astrophysical BHs (3 M_sun,
   10 M_sun, Sgr A* 4.3e6 M_sun, M87* 6.5e9 M_sun), the CMB-equilibrium mass
   threshold (T_H = 2.7255 K), and evaporating PBHs (5e11 kg).
"""

from __future__ import annotations

import json
import math
import time
import urllib.error
import urllib.request
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[4]
CATALOG_PATH = REPO_ROOT / "web" / "data" / "shards" / "physical-sciences.json"
OUT_PATH = Path(__file__).resolve().parent / "jakeybakeypants-audit-results-astr-10050.json"

# CODATA 2018 / IAU exact SI constants
H_BAR = 1.054571817e-34       # J*s
C = 2.99792458e8              # m/s
G = 6.67430e-11               # m^3 kg^-1 s^-2
K_B = 1.380649e-23            # J/K
EV_IN_J = 1.602176634e-19     # J
M_SUN_KG = 1.98847e30         # kg
M_MOON_KG = 7.342e22          # kg
T_CMB_K = 2.7255              # K (Fixsen 2009)
SEC_PER_YR = 365.25 * 86400.0
T_UNIVERSE_YR = 13.797e9      # Planck 2018

BENCHMARK_DOIS = [
    "10.1038/248030a0",           # Hawking (1974) Black hole explosions?
    "10.1007/BF02345020",         # Hawking (1975) Particle creation by black holes
    "10.1103/PhysRevLett.71.3743",  # Page (1993) Information in black hole radiation
    "10.1038/nphys3863",          # Steinhauer (2016) Analogue BEC Hawking radiation
    "10.1088/1361-6633/ac1e31",   # Carr et al. (2021) Constraints on primordial black holes
]

MASS_BENCHMARKS = [
    {"label": "Min stellar BH (3 M_sun)", "mass_kg": 3.0 * M_SUN_KG},
    {"label": "Typical stellar BH (10 M_sun)", "mass_kg": 10.0 * M_SUN_KG},
    {"label": "Sgr A* (4.3e6 M_sun)", "mass_kg": 4.3e6 * M_SUN_KG},
    {"label": "M87* (6.5e9 M_sun)", "mass_kg": 6.5e9 * M_SUN_KG},
    {"label": "Evaporating PBH (5e11 kg)", "mass_kg": 5.0e11},
]


def hawking_metrics(mass_kg: float) -> dict:
    """Compute exact Schwarzschild Hawking temperature, luminosity, peak photon energy, and lifetime."""
    t_h = (H_BAR * C ** 3) / (8.0 * math.pi * G * mass_kg * K_B)
    l_h = (H_BAR * C ** 6) / (15360.0 * math.pi * (G ** 2) * (mass_kg ** 2))
    t_evap_sec = (5120.0 * math.pi * (G ** 2) * (mass_kg ** 3)) / (H_BAR * (C ** 4))
    t_evap_yr = t_evap_sec / SEC_PER_YR
    # Wien displacement peak for Planckian h*nu_peak ~= 2.8214 * k_B * T_H
    e_peak_ev = (2.821439 * K_B * t_h) / EV_IN_J
    # Geometric absorption cross-section = 27*pi*(r_s/2)^2? r_s=2GM/c^2 -> sigma_geo = 27*pi*(GM/c^2)^2
    sigma_sb = (math.pi ** 2 * K_B ** 4) / (60.0 * H_BAR ** 3 * C ** 2)
    r_g = G * mass_kg / (C ** 2)
    sigma_abs = 27.0 * math.pi * (r_g ** 2)
    p_cmb_abs_w = sigma_abs * sigma_sb * (T_CMB_K ** 4)
    return {
        "mass_kg": float(f"{mass_kg:.4e}"),
        "t_hawking_k": float(f"{t_h:.4e}"),
        "t_cmb_over_t_h": float(f"{(T_CMB_K / t_h):.4e}"),
        "luminosity_w": float(f"{l_h:.4e}"),
        "cmb_absorbed_power_w": float(f"{p_cmb_abs_w:.4e}"),
        "cmb_abs_over_hawking_lum": float(f"{(p_cmb_abs_w / l_h):.4e}"),
        "peak_photon_energy_ev": float(f"{e_peak_ev:.4e}"),
        "t_evap_yr": float(f"{t_evap_yr:.4e}"),
        "t_evap_over_age_universe": float(f"{(t_evap_yr / T_UNIVERSE_YR):.4e}"),
    }


def fetch_crossref(doi: str) -> dict:
    """Fetch DOI metadata from Crossref REST API with polite retry."""
    url = f"https://api.crossref.org/works/{doi}"
    req = urllib.request.Request(
        url,
        headers={"User-Agent": "unsolved-science-spec-audit/1.0 (mailto:audit@example.org)"},
    )
    for attempt in range(4):
        try:
            with urllib.request.urlopen(req, timeout=20) as resp:
                msg = json.loads(resp.read().decode("utf-8"))["message"]
                titles = msg.get("title") or [""]
                authors = msg.get("author") or []
                first_author = authors[0].get("family", "") if authors else ""
                issued = (msg.get("issued") or {}).get("date-parts") or [[None]]
                year = issued[0][0] if issued and issued[0] else None
                return {
                    "doi": doi,
                    "status": "ok",
                    "title": titles[0],
                    "first_author": first_author,
                    "year": year,
                    "container": (msg.get("container-title") or [""])[0],
                    "is_referenced_by_count": msg.get("is-referenced-by-count"),
                }
        except urllib.error.HTTPError as exc:
            if exc.code in (429, 500, 502, 503, 504) and attempt < 3:
                time.sleep(1.0 * (attempt + 1))
                continue
            return {"doi": doi, "status": f"http_{exc.code}"}
        except Exception as exc:
            if attempt < 3:
                time.sleep(1.0)
                continue
            return {"doi": doi, "status": f"error:{exc}"}
    return {"doi": doi, "status": "failed"}


def inspect_catalog() -> dict:
    """Inspect ASTR-10050 and its exact duplication against PHYS-10008 and ASTR-10049."""
    with open(CATALOG_PATH, "r", encoding="utf-8") as fh:
        data = json.load(fh)
    probs = data if isinstance(data, list) else data.get("problems", [])
    by_id = {p.get("id"): p for p in probs if p.get("id")}
    target = by_id["ASTR-10050"]
    phys = by_id["PHYS-10008"]
    astr_stmt = str(target.get("statement", "")).strip()
    phys_first_sentence = str(phys.get("statement", "")).split("?")[0].strip() + "?"
    verifier_rel = (target.get("verification") or {}).get("verifier_repo", "")
    verifier_exists = (REPO_ROOT / verifier_rel).exists() if verifier_rel else False
    astr_10049_sub_exists = (REPO_ROOT / "submissions" / "solutions" / "ASTR-10049").exists()
    return {
        "target_id": "ASTR-10050",
        "statement": astr_stmt,
        "phys_10008_first_sentence": phys_first_sentence,
        "verbatim_duplicate_of_phys_10008_sentence": astr_stmt == phys_first_sentence,
        "astr_10049_parent_has_submission": astr_10049_sub_exists,
        "verification": target.get("verification"),
        "verifier_repo_exists": verifier_exists,
    }


def main() -> None:
    catalog_info = inspect_catalog()
    crossref_records = []
    for doi in BENCHMARK_DOIS:
        crossref_records.append(fetch_crossref(doi))
        time.sleep(0.25)

    m_cmb_eq = (H_BAR * C ** 3) / (8.0 * math.pi * G * K_B * T_CMB_K)
    benchmarks = []
    for item in MASS_BENCHMARKS:
        metrics = hawking_metrics(item["mass_kg"])
        metrics["label"] = item["label"]
        benchmarks.append(metrics)

    results = {
        "problem_id": "ASTR-10050",
        "catalog": catalog_info,
        "cmb_equilibrium_threshold": {
            "t_cmb_k": T_CMB_K,
            "m_eq_kg": float(f"{m_cmb_eq:.4e}"),
            "m_eq_in_lunar_masses": round(m_cmb_eq / M_MOON_KG, 3),
        },
        "hawking_benchmarks": benchmarks,
        "crossref_verification": crossref_records,
    }

    with open(OUT_PATH, "w", encoding="utf-8") as fh:
        json.dump(results, fh, indent=2)
        fh.write("\n")

    print(f"Duplicate of PHYS-10008 first sentence: {catalog_info['verbatim_duplicate_of_phys_10008_sentence']} | verifier_exists={catalog_info['verifier_repo_exists']}")
    print(f"T_H = T_CMB ({T_CMB_K} K) threshold mass: {results['cmb_equilibrium_threshold']['m_eq_kg']:.3e} kg ({results['cmb_equilibrium_threshold']['m_eq_in_lunar_masses']} M_Moon)")
    for b in benchmarks:
        print(f"  {b['label']}: T_H={b['t_hawking_k']:.3e} K, L_H={b['luminosity_w']:.3e} W, P_CMB/L_H={b['cmb_abs_over_hawking_lum']:.3e}, t_evap={b['t_evap_yr']:.3e} yr")
    for rec in crossref_records:
        print(f"  Crossref {rec['doi']}: status={rec['status']}, cites={rec.get('is_referenced_by_count')}, title={rec.get('title')}")
    print(f"Saved -> {OUT_PATH}")


if __name__ == "__main__":
    main()
