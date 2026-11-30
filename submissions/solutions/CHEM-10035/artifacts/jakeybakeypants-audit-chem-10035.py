#!/usr/bin/env python3
"""Live specification audit script for CHEM-10035 (universal calibration-free sensors).

Zero external dependencies (Python 3.12 stdlib only).
Queries:
  1. Crossref REST API for landmark calibration-free E-AB & ion-selective electrode theory papers.
  2. PubChem PUG REST API for canonical clinical/environmental ions & analytes (K+, Na+, Ca2+, glucose).
  3. Deterministic Nernst-slope thermal drift & extended Debye-Huckel activity/concentration error audit.
"""

from __future__ import annotations

import json
import math
import time
import urllib.error
import urllib.parse
import urllib.request
from pathlib import Path

R_GAS = 8.314462618
FARADAY = 96485.33212
USER_AGENT = "unsolved-science-spec-audit/1.0 (mailto:audit@unsolvedscience.org)"


def fetch_json(url: str, timeout: int = 20) -> dict:
    for attempt in range(3):
        req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
        try:
            with urllib.request.urlopen(req, timeout=timeout) as resp:
                return json.loads(resp.read().decode("utf-8"))
        except urllib.error.HTTPError as exc:
            if exc.code in (429, 503) and attempt < 2:
                time.sleep(1.5 * (attempt + 1))
                continue
            raise
    raise RuntimeError(f"Failed to fetch {url}")


def audit_crossref() -> list[dict]:
    dois = [
        "10.1073/pnas.1613458114",  # Arroyo-Curras et al. 2017 PNAS (calibration-free aptamer E-AB)
        "10.1021/cr970113+",        # Buhlmann, Pretsch, Bakker 1998 Chem. Rev. (ISEs)
    ]
    results = []
    for doi in dois:
        url = f"https://api.crossref.org/works/{urllib.parse.quote(doi, safe='')}"
        msg = fetch_json(url)["message"]
        results.append({
            "doi": doi,
            "title": (msg.get("title") or [""])[0],
            "container": (msg.get("container-title") or [""])[0],
            "year": (msg.get("issued", {}).get("date-parts") or [[None]])[0][0],
            "is_referenced_by_count": msg.get("is-referenced-by-count"),
            "status": "resolved",
        })

    q_url = (
        "https://api.crossref.org/works?query="
        + urllib.parse.quote("calibration-free electrochemical sensor matrix effects")
        + "&rows=2&select=DOI,title,issued,is-referenced-by-count,container-title"
    )
    for item in fetch_json(q_url)["message"]["items"]:
        results.append({
            "doi": item.get("DOI"),
            "title": (item.get("title") or [""])[0],
            "container": (item.get("container-title") or [""])[0],
            "year": (item.get("issued", {}).get("date-parts") or [[None]])[0][0],
            "is_referenced_by_count": item.get("is-referenced-by-count"),
            "status": "search_hit",
        })
    return results


def audit_pubchem_species() -> list[dict]:
    cids = [
        ("K_ion", 5462222),
        ("Na_ion", 5360545),
        ("Ca_ion", 5460341),
        ("glucose", 5793),
    ]
    props = "MolecularFormula,MolecularWeight,Charge"
    out = []
    for label, cid in cids:
        url = f"https://pubchem.ncbi.nlm.nih.gov/rest/pug/compound/cid/{cid}/property/{props}/JSON"
        data = fetch_json(url)["PropertyTable"]["Properties"][0]
        out.append({
            "label": label,
            "cid": data["CID"],
            "formula": data["MolecularFormula"],
            "molecular_weight": float(data["MolecularWeight"]),
            "charge": data.get("Charge"),
        })
    return out


def compute_calibration_free_drift_audit() -> dict:
    """Compute Nernst slope drift (278..318 K) and Debye-Huckel activity error across matrices."""
    # Extended Debye-Huckel at 298.15 K in water: A = 0.509 M^-0.5, B*a_0 ~ 1.5 M^-0.5
    a_dh = 0.509
    ba0_ca = 1.97  # hydrated Ca2+ ion-size parameter B*a_0 (~0.6 nm * 3.28)
    ba0_k = 0.98   # hydrated K+ (~0.3 nm * 3.28)

    ionic_strengths = [
        ("ultrapure_0.001M", 0.001),
        ("freshwater_0.01M", 0.01),
        ("blood_serum_0.15M", 0.15),
        ("seawater_0.70M", 0.70),
    ]
    activity_sweep = []
    for label, i_str in ionic_strengths:
        sqrt_i = math.sqrt(i_str)
        gamma_k = 10.0 ** (-a_dh * (1.0 ** 2) * sqrt_i / (1.0 + ba0_k * sqrt_i))
        gamma_ca = 10.0 ** (-a_dh * (2.0 ** 2) * sqrt_i / (1.0 + ba0_ca * sqrt_i))
        activity_sweep.append({
            "matrix": label,
            "ionic_strength_M": i_str,
            "gamma_K_plus": round(gamma_k, 4),
            "gamma_Ca_2plus": round(gamma_ca, 4),
            "apparent_Ca_error_vs_pure_water_pct": round(100.0 * (gamma_ca - 1.0), 2),
        })

    # Nernst slope error at fixed 3-decade concentration ratio (1e-4 M vs 1e-1 M) if uncalibrated for T
    temps_k = [278.15, 298.15, 318.15]  # 5 C, 25 C, 45 C
    nernst_t = []
    s_ref = (R_GAS * 298.15 * math.log(10.0)) / FARADAY * 1000.0  # mV/dec at 25 C
    for t_k in temps_k:
        s_t = (R_GAS * t_k * math.log(10.0)) / FARADAY * 1000.0
        # 2-decade activity shift -> potential dE = 2 * s_t; apparent decades using 298K factory slope = dE / s_ref
        apparent_conc_ratio = 10.0 ** (2.0 * (s_t / s_ref))
        rel_conc_error_pct = 100.0 * (apparent_conc_ratio / 100.0 - 1.0)
        nernst_t.append({
            "T_K": t_k,
            "T_C": round(t_k - 273.15, 1),
            "nernst_slope_mV_dec": round(s_t, 2),
            "2decade_conc_error_without_T_comp_pct": round(rel_conc_error_pct, 2),
        })

    return {
        "debye_huckel_matrix_activity_sweep": activity_sweep,
        "nernst_temperature_drift_sweep": nernst_t,
    }


def main() -> int:
    crossref_hits = audit_crossref()
    species = audit_pubchem_species()
    drift_audit = compute_calibration_free_drift_audit()

    resolved = sum(1 for x in crossref_hits if x["status"] == "resolved")
    if resolved < 2 or len(species) != 4:
        raise RuntimeError("Live API verification failed.")

    summary = {
        "problem_id": "CHEM-10035",
        "crossref_resolved_dois": resolved,
        "crossref_hits": crossref_hits,
        "pubchem_species": species,
        "calibration_free_drift_audit": drift_audit,
    }
    out_path = Path(__file__).with_name("jakeybakeypants-audit-chem-10035-results.json")
    out_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
