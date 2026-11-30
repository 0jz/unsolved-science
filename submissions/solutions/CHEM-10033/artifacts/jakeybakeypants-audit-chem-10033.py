#!/usr/bin/env python3
"""Live specification audit script for CHEM-10033 (ambient scalable ammonia synthesis).

Zero external dependencies (Python 3.12 stdlib only).
Queries:
  1. Crossref REST API for Andersen 2019 (15N2 protocol), Du 2022 (Li-NRR), Hoffman 2014 (Nitrogenase).
  2. PubChem PUG REST API for N2, NH3, H2, Li molar masses.
  3. Deterministic Faraday-law energy intensity (kWh/kg NH3) & areal production rate across (V_cell, FE).
"""

from __future__ import annotations

import json
import time
import urllib.error
import urllib.parse
import urllib.request
from pathlib import Path

FARADAY = 96485.33212  # C/mol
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
        "10.1038/s41586-019-1260-x",  # Andersen et al. 2019 Nature (15N2 rigorous eNRR protocol)
        "10.1038/s41586-022-05108-y",  # Du et al. 2022 Nature (Li-mediated ~100% FE)
        "10.1021/cr400641x",          # Hoffman et al. 2014 Chem. Rev. (Nitrogenase)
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
    return results


def audit_pubchem_species() -> list[dict]:
    cids = [
        ("N2", 947),
        ("NH3", 222),
        ("H2", 783),
        ("Li", 3028194),
    ]
    props = "MolecularFormula,MolecularWeight"
    out = []
    for label, cid in cids:
        url = f"https://pubchem.ncbi.nlm.nih.gov/rest/pug/compound/cid/{cid}/property/{props}/JSON"
        data = fetch_json(url)["PropertyTable"]["Properties"][0]
        out.append({
            "label": label,
            "cid": data["CID"],
            "formula": data["MolecularFormula"],
            "molecular_weight": float(data["MolecularWeight"]),
        })
    return out


def compute_faraday_nh3_energy_grid(mw_nh3_g_mol: float) -> dict:
    """Compute electrical energy intensity (kWh/kg NH3) = 3*F*V_cell / (FE * M_NH3 * 3600)."""
    kg_per_mol = mw_nh3_g_mol * 1e-3
    # 3 electrons per NH3 (N2 + 6H+ + 6e- -> 2 NH3)
    # Thermodynamic reversible potential for 2 N2 + 6 H2O -> 4 NH3 + 3 O2: ~1.17 V
    cases = [
        ("thermo_floor_1.17V_100pct_FE", 1.17, 1.00),
        ("ideal_aqueous_2.00V_80pct_FE", 2.00, 0.80),
        ("typical_eNRR_2.50V_5pct_FE", 2.50, 0.05),
        ("low_FE_eNRR_2.50V_1pct_FE", 2.50, 0.01),
        ("Li_NRR_4.30V_95pct_FE", 4.30, 0.95),
        ("Li_NRR_4.30V_60pct_FE", 4.30, 0.60),
    ]
    hb_baseline_kwh_kg = 9.0  # Modern Haber-Bosch ~8.0-9.5 kWh/kg NH3 (CH4/H2 basis)
    rows = []
    for label, v_cell, fe in cases:
        kwh_kg = (3.0 * FARADAY * v_cell) / (fe * kg_per_mol * 3_600_000.0)
        rows.append({
            "regime": label,
            "cell_voltage_V": v_cell,
            "faradaic_efficiency_pct": round(100.0 * fe, 1),
            "energy_kWh_per_kg_NH3": round(kwh_kg, 2),
            "ratio_vs_Haber_Bosch_9kWh": round(kwh_kg / hb_baseline_kwh_kg, 2),
        })

    # Areal rate at j_NH3 = 300 mA/cm2 (3000 A/m2): mol NH3 / (m2 * s) = j / (3 * F)
    j_target_a_m2 = 3000.0
    kg_m2_day = (j_target_a_m2 / (3.0 * FARADAY)) * kg_per_mol * 86400.0
    # Typical false-positive eNRR nmol/h/cm2 -> ~1e-5 A/cm2 = 0.1 A/m2
    kg_m2_day_nmol_scale = (0.1 / (3.0 * FARADAY)) * kg_per_mol * 86400.0

    return {
        "haber_bosch_baseline_kWh_per_kg": hb_baseline_kwh_kg,
        "energy_matrix": rows,
        "areal_productivity_at_300mA_cm2_kg_m2_day": round(kg_m2_day, 2),
        "areal_productivity_at_10uA_cm2_contamination_floor_kg_m2_day": round(kg_m2_day_nmol_scale, 5),
    }


def main() -> int:
    crossref_hits = audit_crossref()
    species = audit_pubchem_species()
    mw_nh3 = next(s["molecular_weight"] for s in species if s["label"] == "NH3")
    energy_audit = compute_faraday_nh3_energy_grid(mw_nh3)

    resolved = sum(1 for x in crossref_hits if x["status"] == "resolved")
    if resolved < 3 or len(species) != 4:
        raise RuntimeError("Live API verification failed.")

    summary = {
        "problem_id": "CHEM-10033",
        "crossref_resolved_dois": resolved,
        "crossref_hits": crossref_hits,
        "pubchem_species": species,
        "nh3_faraday_energy_audit": energy_audit,
    }
    out_path = Path(__file__).with_name("jakeybakeypants-audit-chem-10033-results.json")
    out_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
