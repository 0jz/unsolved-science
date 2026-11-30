#!/usr/bin/env python3
"""Live specification audit script for CHEM-10013 (organic electrochemistry reliability).

Zero external dependencies (Python 3.12 stdlib only).
Queries:
  1. Crossref REST API for authoritative organic electrochemistry reviews & standardization studies.
  2. PubChem PUG REST API for canonical industrial/benchmark electroorganic species.
  3. Deterministic Butler-Volmer + ohmic iR + Faraday efficiency fouling audit at 298.15 K.
"""

from __future__ import annotations

import json
import math
import urllib.parse
import urllib.request
from pathlib import Path

# CODATA 2022 constants
R_GAS = 8.314462618
FARADAY = 96485.33212
T_REF = 298.15

USER_AGENT = "unsolved-science-spec-audit/1.0 (https://github.com/Okidoki9903/unsolved-science)"


def fetch_json(url: str, timeout: int = 20) -> dict:
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return json.loads(resp.read().decode("utf-8"))


def audit_crossref() -> list[dict]:
    dois = [
        "10.1021/acs.chemrev.7b00397",  # Yan et al. 2017 Chem. Rev. (Synthetic Organic Electrochemistry)
        "10.1021/acs.accounts.9b00539", # Kingston et al. 2020 Acc. Chem. Res. (Electroorganic synthesis)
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
        + urllib.parse.quote("adiponitrile Monsanto electrochemical synthesis organic redox")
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
        ("acrylonitrile", "acrylonitrile"),
        ("adiponitrile", "adiponitrile"),
        ("TEMPO", "TEMPO"),
        ("TBABF4", "tetrabutylammonium tetrafluoroborate"),
    ]
    props = "MolecularFormula,MolecularWeight,TPSA"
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
            "tpsa_A2": data.get("TPSA"),
        })
    return out


def compute_galvanostatic_selectivity_collapse() -> list[dict]:
    """Compute working-electrode potential E_we, ohmic loss iR, and Faradaic efficiency vs fouling/current."""
    # Target oxidation E1 = 1.20 V (mass-transport ceiling j_lim_target = 12 mA/cm2),
    # parasitic solvent/over-oxidation E2 = 1.65 V (unconstrained).
    e1_v = 1.20
    e2_v = 1.65
    j0_1 = 0.25   # mA/cm2 exchange current density
    j0_2 = 0.05   # mA/cm2
    j_lim_1 = 12.0  # mA/cm2 diffusion-limited plateau for target substrate
    alpha = 0.5
    f_rt = FARADAY / (R_GAS * T_REF)

    cases = [
        ("clean_low_current_5mA", 5.0, 1.0, 10.0),
        ("moderate_current_10mA", 10.0, 1.0, 25.0),
        ("fouled_area_50pct_10mA", 10.0, 0.50, 50.0),
        ("fouled_area_25pct_10mA", 10.0, 0.25, 100.0),
        ("high_current_scaleup_30mA", 30.0, 1.0, 100.0),
    ]

    rows = []
    for label, i_tot_ma, active_area_cm2, r_uncomp_ohm in cases:
        j_target_req = i_tot_ma / active_area_cm2

        def total_j(e_v: float) -> float:
            # Koutecky-Levich mixed activation + mass-transport limit for target reaction 1
            j_kin_1 = j0_1 * math.exp(alpha * f_rt * (e_v - e1_v)) if e_v > e1_v else 0.0
            j1 = (j_kin_1 * j_lim_1) / (j_kin_1 + j_lim_1) if j_kin_1 > 0 else 0.0
            j2 = j0_2 * math.exp(alpha * f_rt * (e_v - e2_v)) if e_v > e2_v else 0.0
            return j1 + j2

        # Bisection for working electrode potential E_we achieving total current density j_target_req
        lo, hi = 1.20, 2.50
        for _ in range(80):
            mid = 0.5 * (lo + hi)
            if total_j(mid) < j_target_req:
                lo = mid
            else:
                hi = mid
        e_we = 0.5 * (lo + hi)
        j_kin_1 = j0_1 * math.exp(alpha * f_rt * (e_we - e1_v))
        j1 = (j_kin_1 * j_lim_1) / (j_kin_1 + j_lim_1)
        j2 = j0_2 * math.exp(alpha * f_rt * (e_we - e2_v)) if e_we > e2_v else 0.0
        faradaic_eff_pct = 100.0 * j1 / (j1 + j2)
        ohmic_drop_v = (i_tot_ma * 1e-3) * r_uncomp_ohm

        rows.append({
            "case": label,
            "current_mA": i_tot_ma,
            "active_area_cm2": active_area_cm2,
            "apparent_j_mA_cm2": round(j_target_req, 2),
            "E_we_vs_SCE_V": round(e_we, 4),
            "ohmic_iR_drop_V": round(ohmic_drop_v, 3),
            "faradaic_efficiency_pct": round(faradaic_eff_pct, 2),
        })
    return rows


def main() -> int:
    crossref_hits = audit_crossref()
    pubchem_species = audit_pubchem_species()
    selectivity = compute_galvanostatic_selectivity_collapse()

    resolved = sum(1 for x in crossref_hits if x["status"] == "resolved")
    if resolved < 2 or len(pubchem_species) != 4:
        raise RuntimeError("Live API verification failed.")

    summary = {
        "problem_id": "CHEM-10013",
        "crossref_resolved_dois": resolved,
        "crossref_hits": crossref_hits,
        "pubchem_species": pubchem_species,
        "galvanostatic_fouling_selectivity_audit": selectivity,
    }
    out_path = Path(__file__).with_name("jakeybakeypants-audit-chem-10013-results.json")
    out_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
