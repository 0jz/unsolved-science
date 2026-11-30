#!/usr/bin/env python3
"""Live specification audit script for CHEM-10019 (thermodynamic synthesis of complex catenanes).

Zero external dependencies (Python 3.12 stdlib only).
Queries:
  1. Crossref REST API for landmark thermodynamic self-assembly of Borromean rings, knots & catenanes.
  2. PubChem PUG REST API for canonical dynamic-covalent / coordination catenane building blocks.
  3. Deterministic n*M <-> C_n mass-action dilution collapse audit for n=2, 3, 5 catenanes.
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
T_REF = 298.15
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
        "10.1126/science.1096914",   # Chichak et al. 2004 Science (Molecular Borromean Rings)
        "10.1126/science.1227032",   # Ponnuswamy et al. 2012 Science (Organic Trefoil Knot)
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
        + urllib.parse.quote("thermodynamic self-assembly catenane dynamic covalent library")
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


def audit_pubchem_building_blocks() -> list[dict]:
    queries = [
        ("2,6-pyridinedicarboxaldehyde", "2,6-pyridinedicarboxaldehyde"),
        ("4,4'-bipyridine", "4,4'-bipyridine"),
        ("1,4-benzenediamine", "1,4-benzenediamine"),
        ("1,5-dimethoxynaphthalene", "1,5-dimethoxynaphthalene"),
    ]
    props = "MolecularFormula,MolecularWeight,HBondDonorCount,HBondAcceptorCount"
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


def solve_catenane_fraction(n: int, k_n: float, c_tot_m: float) -> float:
    """Solve [M] + n * K_n * [M]^n = c_tot for free macrocycle [M], return fraction in C_n."""
    lo, hi = 0.0, c_tot_m
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        val = mid + n * k_n * (mid ** n)
        if val < c_tot_m:
            lo = mid
        else:
            hi = mid
    m_eq = 0.5 * (lo + hi)
    return (n * k_n * (m_eq ** n)) / c_tot_m


def compute_dilution_dissociation_audit() -> list[dict]:
    """Calibrate K_n so C_n achieves 90.0% yield at c_prep = 10 mM, then test dilution without trapping."""
    c_prep = 1.0e-2  # 10 mM
    f_prep = 0.90
    dilutions = [1.0e-2, 1.0e-3, 1.0e-4, 1.0e-5]  # 10 mM, 1 mM, 0.1 mM, 10 uM

    rows = []
    for n in (2, 3, 5):
        # At 90% yield: [M] = 0.1 * c_prep, n * [C_n] = 0.9 * c_prep -> K_n = (0.9 * c_prep / n) / (0.1 * c_prep)^n
        m_prep = (1.0 - f_prep) * c_prep
        k_n = (f_prep * c_prep / n) / (m_prep ** n)
        dg_kj_mol = -(R_GAS * T_REF * math.log(k_n)) / 1000.0
        fracs = {}
        for c_m in dilutions:
            frac = solve_catenane_fraction(n, k_n, c_m)
            fracs[f"{c_m:.0e}_M"] = round(100.0 * frac, 5)
        rows.append({
            "catenane_order_n": n,
            "K_n_M_pow_1_minus_n": float(f"{k_n:.3e}"),
            "effective_dG_kJ_mol_at_298K": round(dg_kj_mol, 2),
            "yield_pct_across_dilutions": fracs,
        })
    return rows


def main() -> int:
    crossref_hits = audit_crossref()
    pubchem_blocks = audit_pubchem_building_blocks()
    dilution_audit = compute_dilution_dissociation_audit()

    resolved = sum(1 for x in crossref_hits if x["status"] == "resolved")
    if resolved < 2 or len(pubchem_blocks) != 4:
        raise RuntimeError("Live API verification failed.")

    summary = {
        "problem_id": "CHEM-10019",
        "crossref_resolved_dois": resolved,
        "crossref_hits": crossref_hits,
        "pubchem_building_blocks": pubchem_blocks,
        "trap_free_dilution_collapse_audit": dilution_audit,
    }
    out_path = Path(__file__).with_name("jakeybakeypants-audit-chem-10019-results.json")
    out_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
