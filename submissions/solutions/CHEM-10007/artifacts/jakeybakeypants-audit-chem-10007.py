#!/usr/bin/env python3
"""Live specification audit script for CHEM-10007 (configurational entropy & catalyst redispersion).

Zero external dependencies (Python 3.12 stdlib only).
Queries:
  1. Crossref REST API for landmark thermally driven nanoparticle-to-single-atom papers.
  2. PubChem PUG REST API for representative metal/support/adsorbate species (Pt, Pd, CeO2, CO).
  3. Deterministic Langmuir-McLean configurational entropy equilibrium model across (dH_disp, T, loading).
"""

from __future__ import annotations

import json
import math
import urllib.parse
import urllib.request
from pathlib import Path

KB_EV_K = 8.617333262e-5  # CODATA 2022 Boltzmann constant in eV/K
USER_AGENT = "unsolved-science-spec-audit/1.0 (https://github.com/Okidoki9903/unsolved-science)"


def fetch_json(url: str, timeout: int = 20) -> dict:
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return json.loads(resp.read().decode("utf-8"))


def audit_crossref() -> list[dict]:
    dois = [
        "10.1126/science.aaf8800",        # Jones et al. 2016 Science (Pt/CeO2 atom trapping)
        "10.1038/s41565-018-0197-9",      # Wei et al. 2018 Nat. Nanotechnol. (NP -> single atoms)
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
        + urllib.parse.quote("single atom catalyst redispersion sintering configurational entropy")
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
    cids = [
        ("Pt", 23939),
        ("Pd", 23938),
        ("CeO2", 73963),
        ("CO", 281),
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


def compute_entropic_redispersion_phase_grid() -> list[dict]:
    """Exact ideal lattice-gas equilibrium: theta_eq = 1 / (1 + exp(dH_disp / (kB*T)))."""
    loading_x = 0.01  # 1% metal-to-surface-site ratio
    temps_k = [773.15, 1073.15, 1273.15]  # 500 C, 800 C, 1000 C
    dh_values_ev = [0.30, 0.50, 1.00, 1.50]

    grid = []
    for dh in dh_values_ev:
        for t_k in temps_k:
            kbt = KB_EV_K * t_k
            theta_eq = 1.0 / (1.0 + math.exp(dh / kbt))
            dispersed_frac = min(1.0, theta_eq / loading_x)
            # Crossover temperature where theta_eq == loading_x (100% dispersion threshold)
            t_cross_k = dh / (KB_EV_K * math.log((1.0 - loading_x) / loading_x))
            grid.append({
                "dH_disp_eV": dh,
                "T_K": t_k,
                "T_C": round(t_k - 273.15, 1),
                "loading_x": loading_x,
                "theta_eq": round(theta_eq, 8),
                "dispersed_metal_pct": round(100.0 * dispersed_frac, 4),
                "T_crossover_100pct_K": round(t_cross_k, 1),
            })
    return grid


def main() -> int:
    crossref_hits = audit_crossref()
    pubchem_species = audit_pubchem_species()
    phase_grid = compute_entropic_redispersion_phase_grid()

    resolved = sum(1 for x in crossref_hits if x["status"] == "resolved")
    if resolved < 2 or len(pubchem_species) != 4:
        raise RuntimeError("Live API verification failed.")

    summary = {
        "problem_id": "CHEM-10007",
        "crossref_resolved_dois": resolved,
        "crossref_hits": crossref_hits,
        "pubchem_species": pubchem_species,
        "entropic_redispersion_phase_grid": phase_grid,
    }
    out_path = Path(__file__).with_name("jakeybakeypants-audit-chem-10007-results.json")
    out_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
