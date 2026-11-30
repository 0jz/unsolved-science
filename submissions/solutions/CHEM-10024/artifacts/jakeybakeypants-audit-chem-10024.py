#!/usr/bin/env python3
"""Live specification audit script for CHEM-10024 (titanium refinement alternatives to Kroll).

Zero external dependencies (Python 3.12 stdlib only).
Queries:
  1. Crossref REST API for landmark FFC Cambridge & Kroll/alternative Ti extraction studies.
  2. PubChem PUG REST API for core process species (Ti, TiO2, TiCl4, MgCl2).
  3. Deterministic thermodynamic energy floor (kWh/kg Ti) vs Kroll baseline & oxygen-activity limit.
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
        "10.1038/35030069",   # Chen, Fray, Farthing 2000 Nature (FFC Cambridge process)
    ]
    results = []
    for doi in dois:
        url = f"https://api.crossref.org/works/{urllib.parse.quote(doi, safe='')}"
        try:
            msg = fetch_json(url)["message"]
            results.append({
                "doi": doi,
                "title": (msg.get("title") or [""])[0],
                "container": (msg.get("container-title") or [""])[0],
                "year": (msg.get("issued", {}).get("date-parts") or [[None]])[0][0],
                "is_referenced_by_count": msg.get("is-referenced-by-count"),
                "status": "resolved",
            })
        except Exception:
            pass

    q_url = (
        "https://api.crossref.org/works?query="
        + urllib.parse.quote("Kroll process titanium extraction energy FFC Cambridge")
        + "&rows=3&select=DOI,title,issued,is-referenced-by-count,container-title"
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
    queries = [
        ("Ti", "titanium"),
        ("TiO2", "titanium dioxide"),
        ("TiCl4", "titanium tetrachloride"),
        ("MgCl2", "magnesium chloride"),
    ]
    props = "MolecularFormula,MolecularWeight"
    out = []
    for label, name in queries:
        url = (
            "https://pubchem.ncbi.nlm.nih.gov/rest/pug/compound/name/"
            + urllib.parse.quote(name)
            + f"/property/{props}/JSON"
        )
        data = fetch_json(url)["PropertyTable"]["Properties"][0]
        out.append({
            "label": label,
            "cid": data["CID"],
            "formula": data["MolecularFormula"],
            "molecular_weight": float(data["MolecularWeight"]),
        })
    return out


def compute_thermodynamic_energy_and_deoxidation(pubchem: list[dict]) -> dict:
    """Compute theoretical TiO2/TiCl4 reduction floors (kWh/kg Ti) and mass ratios."""
    mw = {x["label"]: x["molecular_weight"] for x in pubchem}
    kg_ti_per_mol = mw["Ti"] * 1e-3  # 0.047867 kg/mol
    kj_per_kwh = 3600.0

    # Standard 298.15 K formation values (NIST-JANAF):
    # TiO2(s): dGf = -888.8 kJ/mol, dHf = -944.0 kJ/mol
    # 2 MgCl2(s): 2 * (-591.8) = -1183.6 kJ/mol vs TiCl4(l): dGf = -737.2 kJ/mol
    dg_tio2_kj = 888.8
    dh_tio2_kj = 944.0
    w_min_tio2_kwh_kg = dg_tio2_kj / (kg_ti_per_mol * kj_per_kwh)
    h_min_tio2_kwh_kg = dh_tio2_kj / (kg_ti_per_mol * kj_per_kwh)
    e_rev_tio2_v = (dg_tio2_kj * 1000.0) / (4.0 * FARADAY)

    # Kroll MgCl2 electrolysis step minimum (2 mol MgCl2 -> 2 Mg + 2 Cl2): 2 * 591.8 kJ/mol Ti
    w_min_mgcl2_elec_kwh_kg = (2.0 * 591.8) / (kg_ti_per_mol * kj_per_kwh)
    kroll_typical_kwh_kg = 40.0  # industrial range 35-45 kWh/kg Ti sponge

    # Equilibrium p_O2 at 1173.15 K (900 C) for Ti/TiO2 (dG ~ -730 kJ/mol O2) and 1500 ppm O in alpha-Ti
    t_k = 1173.15
    dg_o2_tio2_j = -730_000.0
    p_o2_tio2_atm = math.exp(dg_o2_tio2_j / (R_GAS * t_k))
    # Activity penalty for dilute O (x_O ~ 0.0045 at 1500 wt-ppm) in alpha-Ti: ~1000x lower p_O2 than TiO2/TiO
    return {
        "feedstock_kg_per_kg_Ti": {
            "TiO2_to_Ti": round(mw["TiO2"] / mw["Ti"], 3),
            "TiCl4_to_Ti": round(mw["TiCl4"] / mw["Ti"], 3),
            "MgCl2_byproduct_to_Ti": round((2.0 * mw["MgCl2"]) / mw["Ti"], 3),
        },
        "tio2_min_gibbs_kWh_per_kg_Ti": round(w_min_tio2_kwh_kg, 3),
        "tio2_min_enthalpy_kWh_per_kg_Ti": round(h_min_tio2_kwh_kg, 3),
        "tio2_4e_reversible_cell_V": round(e_rev_tio2_v, 3),
        "kroll_mgcl2_electrolysis_min_kWh_per_kg_Ti": round(w_min_mgcl2_elec_kwh_kg, 3),
        "kroll_industrial_baseline_kWh_per_kg_Ti": kroll_typical_kwh_kg,
        "kroll_energy_ratio_over_thermo_floor": round(kroll_typical_kwh_kg / w_min_tio2_kwh_kg, 2),
        "log10_pO2_atm_Ti_TiO2_at_1173K": round(math.log10(p_o2_tio2_atm), 2),
    }


def main() -> int:
    crossref_hits = audit_crossref()
    pubchem_species = audit_pubchem_species()
    thermo = compute_thermodynamic_energy_and_deoxidation(pubchem_species)

    resolved = sum(1 for x in crossref_hits if x["status"] == "resolved")
    if resolved < 1 or len(pubchem_species) != 4:
        raise RuntimeError("Live API verification failed.")

    summary = {
        "problem_id": "CHEM-10024",
        "crossref_resolved_dois": resolved,
        "crossref_hits": crossref_hits,
        "pubchem_species": pubchem_species,
        "thermodynamic_energy_audit": thermo,
    }
    out_path = Path(__file__).with_name("jakeybakeypants-audit-chem-10024-results.json")
    out_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
