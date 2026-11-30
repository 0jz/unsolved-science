#!/usr/bin/env python3
"""Live specification audit script for CHEM-10004 (dynamic ion coordination in electrolytes).

Zero external dependencies (Python 3.12 stdlib only).
Queries:
  1. Crossref REST API for seminal water-in-salt & solid-state ion transport benchmarks.
  2. PubChem PUG REST API for canonical electrolyte species descriptors (LiTFSI, LiPF6, EC, DMC).
  3. Deterministic Debye-Huckel / Bjerrum / inter-ionic spacing breakdown across concentrations.
"""

from __future__ import annotations

import json
import math
import urllib.parse
import urllib.request
from pathlib import Path

# CODATA 2022 physical constants (SI)
E_CHARGE = 1.602176634e-19
KB = 1.380649e-23
EPS0 = 8.8541878188e-12
NA = 6.02214076e23
T_REF = 298.15  # K

USER_AGENT = "unsolved-science-spec-audit/1.0 (https://github.com/Okidoki9903/unsolved-science)"


def fetch_json(url: str, timeout: int = 20) -> dict:
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return json.loads(resp.read().decode("utf-8"))


def audit_crossref() -> list[dict]:
    dois = [
        "10.1126/science.aab1595",   # Suo et al. 2015 Science ("Water-in-salt" electrolyte)
        "10.1038/nenergy.2016.141",  # Janek & Zeier 2016 Nat. Energy (solid-state battery interfaces)
        "10.1021/acs.chemrev.9b00531",  # Borodin et al. 2020 Chem. Rev. (uncharted waters: superconcentrated)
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
        + urllib.parse.quote("superconcentrated electrolyte ion coordination solid-state transference number")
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


def audit_pubchem_electrolytes() -> list[dict]:
    # Canonical PubChem CIDs: LiTFSI (16213537 or name), LiPF6 (23676414 or name), EC (7303), DMC (12021)
    names = [
        ("LiTFSI", "bis(trifluoromethane)sulfonimide lithium salt"),
        ("LiPF6", "lithium hexafluorophosphate"),
        ("EC", "ethylene carbonate"),
        ("DMC", "dimethyl carbonate"),
    ]
    props = "MolecularFormula,MolecularWeight,TPSA,HBondDonorCount,HBondAcceptorCount,Charge"
    out = []
    for label, query_name in names:
        url = (
            "https://pubchem.ncbi.nlm.nih.gov/rest/pug/compound/name/"
            + urllib.parse.quote(query_name)
            + f"/property/{props}/JSON"
        )
        data = fetch_json(url)["PropertyTable"]["Properties"][0]
        out.append({
            "label": label,
            "cid": data["CID"],
            "formula": data["MolecularFormula"],
            "molecular_weight": float(data["MolecularWeight"]),
            "tpsa_A2": data.get("TPSA"),
            "hbond_acceptors": data.get("HBondAcceptorCount"),
            "charge": data.get("Charge"),
        })
    return out


def compute_continuum_breakdown() -> list[dict]:
    """Compare Debye length, Bjerrum length, and mean ion spacing across 1:1 electrolyte regimes."""
    regimes = [
        ("dilute_aqueous_0.01M", 0.01, 78.4),
        ("standard_aqueous_1.0M", 1.0, 78.4),
        ("carbonate_1.0M_EC_DMC", 1.0, 20.0),
        ("water_in_salt_5.1M_approx_21m", 5.1, 78.4),
        ("superconcentrated_carbonate_4.0M", 4.0, 20.0),
    ]
    li_o_bond_nm = 0.195  # typical Li+-O first-shell coordination distance
    out = []
    for name, c_mol_l, eps_r in regimes:
        # 1:1 electrolyte: ionic strength I = c (mol/L) -> 1000 * c (mol/m^3)
        c_m3 = c_mol_l * 1000.0
        n_total_m3 = 2.0 * c_m3 * NA  # total cations + anions per m^3
        debye_m = math.sqrt((eps_r * EPS0 * KB * T_REF) / (n_total_m3 * E_CHARGE * E_CHARGE))
        bjerrum_m = (E_CHARGE * E_CHARGE) / (4.0 * math.pi * eps_r * EPS0 * KB * T_REF)
        mean_spacing_m = n_total_m3 ** (-1.0 / 3.0)

        debye_nm = debye_m * 1e9
        bjerrum_nm = bjerrum_m * 1e9
        spacing_nm = mean_spacing_m * 1e9
        out.append({
            "regime": name,
            "concentration_M": c_mol_l,
            "dielectric_constant": eps_r,
            "debye_length_nm": round(debye_nm, 4),
            "bjerrum_length_nm": round(bjerrum_nm, 4),
            "mean_ion_spacing_nm": round(spacing_nm, 4),
            "coupling_ratio_bjerrum_over_spacing": round(bjerrum_nm / spacing_nm, 3),
            "debye_below_Li_O_shell": debye_nm < li_o_bond_nm,
            "debye_below_mean_spacing": debye_nm < spacing_nm,
        })
    return out


def main() -> int:
    crossref_hits = audit_crossref()
    pubchem_species = audit_pubchem_electrolytes()
    continuum_audit = compute_continuum_breakdown()

    resolved = sum(1 for x in crossref_hits if x["status"] == "resolved")
    if resolved < 3 or len(pubchem_species) != 4:
        raise RuntimeError("Live API verification failed.")

    summary = {
        "problem_id": "CHEM-10004",
        "crossref_resolved_dois": resolved,
        "crossref_hits": crossref_hits,
        "pubchem_electrolyte_species": pubchem_species,
        "continuum_breakdown_audit": continuum_audit,
    }
    out_path = Path(__file__).with_name("jakeybakeypants-audit-chem-10004-results.json")
    out_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
