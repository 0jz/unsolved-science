#!/usr/bin/env python3
"""Live specification audit script for CHEM-10012 (aryl diazonium dediazotization mechanism).

Zero external dependencies (Python 3.12 stdlib only).
Queries:
  1. Crossref REST API for seminal SN1 vs radical dediazotization mechanistic reviews & studies.
  2. PubChem PUG REST API for canonical arenediazonium & solvent/reagent descriptors.
  3. Deterministic Eyring SN1 vs Marcus outer-sphere SET branching model at 298.15 K.
"""

from __future__ import annotations

import json
import math
import urllib.parse
import urllib.request
from pathlib import Path

# CODATA 2022 constants
KB = 1.380649e-23
H_PLANCK = 6.62607015e-34
R_GAS = 8.314462618         # J/(mol*K)
FARADAY = 96485.33212       # C/mol
T_REF = 298.15              # K

USER_AGENT = "unsolved-science-spec-audit/1.0 (https://github.com/Okidoki9903/unsolved-science)"


def fetch_json(url: str, timeout: int = 20) -> dict:
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return json.loads(resp.read().decode("utf-8"))


def audit_crossref() -> list[dict]:
    dois = [
        "10.1021/cr00087a004",   # Galli 1988 Chem. Rev. (Radical reactions of arenediazonium ions)
        "10.1021/ja00837a017",   # Swain et al. 1975 JACS (phenyl cation / SN1 dediazotization)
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
        + urllib.parse.quote("aryl diazonium dediazotization SN1 radical aryl cation mechanism")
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
        ("benzenediazonium", "benzenediazonium"),
        ("benzenediazonium_BF4", "benzenediazonium tetrafluoroborate"),
        ("TFE", "2,2,2-trifluoroethanol"),
        ("KI", "potassium iodide"),
    ]
    props = "MolecularFormula,MolecularWeight,Charge"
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
            "charge": data.get("Charge"),
        })
    return out


def compute_sn1_vs_set_branching() -> list[dict]:
    """Compare unimolecular SN1 rate vs outer-sphere Marcus SET rate across donor redox potentials."""
    eyring_pref = (KB * T_REF) / H_PLANCK
    dg_sn1_j = 105_000.0  # ~105 kJ/mol for PhN2+ heterolysis in water at 298 K
    k_sn1 = eyring_pref * math.exp(-dg_sn1_j / (R_GAS * T_REF))

    e_diaz_v = 0.30       # representative ArN2+/ArN2* reduction potential vs SCE (V)
    lambda_j = 100_000.0  # Marcus reorganization energy ~100 kJ/mol
    nu_conc_m = 0.10      # 0.10 M nucleophile/reductant concentration

    donors = [
        ("water_nonreducing", 2.00),
        ("weak_donor_1.15V", 1.15),
        ("crossover_donor_1.00V", 1.00),
        ("iodide_or_halide_0.55V", 0.55),
        ("Cu_I_or_strong_SET_0.15V", 0.15),
    ]

    rows = []
    for name, e_donor_v in donors:
        dg_set_j = FARADAY * (e_donor_v - e_diaz_v)
        dg_act_set_j = ((lambda_j + dg_set_j) ** 2) / (4.0 * lambda_j)
        k_set_bimol = min(1.0e10, 1.0e11 * math.exp(-dg_act_set_j / (R_GAS * T_REF)))
        rate_set_pseudo1 = k_set_bimol * nu_conc_m
        radical_frac = rate_set_pseudo1 / (rate_set_pseudo1 + k_sn1)
        rows.append({
            "donor_regime": name,
            "E_donor_vs_SCE_V": e_donor_v,
            "dG_SET_kJ_mol": round(dg_set_j / 1000.0, 2),
            "dG_act_SET_kJ_mol": round(dg_act_set_j / 1000.0, 2),
            "k_SN1_s_inv": float(f"{k_sn1:.3e}"),
            "pseudo1_k_SET_s_inv": float(f"{rate_set_pseudo1:.3e}"),
            "radical_branching_pct": round(100.0 * radical_frac, 4),
            "dominant_mechanism": "Radical_SET" if radical_frac > 0.5 else "SN1_heterolytic",
        })
    return rows


def main() -> int:
    crossref_hits = audit_crossref()
    pubchem_species = audit_pubchem_species()
    branching = compute_sn1_vs_set_branching()

    resolved = sum(1 for x in crossref_hits if x["status"] == "resolved")
    if resolved < 2 or len(pubchem_species) != 4:
        raise RuntimeError("Live API verification failed.")

    summary = {
        "problem_id": "CHEM-10012",
        "crossref_resolved_dois": resolved,
        "crossref_hits": crossref_hits,
        "pubchem_species": pubchem_species,
        "sn1_vs_set_branching_audit": branching,
    }
    out_path = Path(__file__).with_name("jakeybakeypants-audit-chem-10012-results.json")
    out_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
