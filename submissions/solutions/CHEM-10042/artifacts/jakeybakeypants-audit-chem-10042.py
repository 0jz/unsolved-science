#!/usr/bin/env python3
"""Live specification audit script for CHEM-10042 (biosynthetic pathway manipulation yield).

Zero external dependencies (Python 3.12 stdlib only).
Queries:
  1. Crossref REST API for landmark heterologous biosynthesis papers (artemisinic acid, taxadiene, opioids).
  2. PubChem PUG REST API for glucose & target biosynthetic molecules (1,3-PDO, artemisinic acid, taxadiene, paclitaxel).
  3. Deterministic carbon-balance & degree-of-reduction (gamma) maximum theoretical mass yields on glucose.
"""

from __future__ import annotations

import json
import re
import time
import urllib.error
import urllib.parse
import urllib.request
from pathlib import Path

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
        "10.1038/nature12051",       # Paddon et al. 2013 Nature (25 g/L artemisinic acid in yeast)
        "10.1126/science.1191652",   # Ajikumar et al. 2010 Science (taxadiene pathway engineering)
        "10.1126/science.aac9373",   # Galanie et al. 2015 Science (opioids in yeast)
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


def parse_formula(formula: str) -> dict[str, int]:
    counts: dict[str, int] = {}
    for elem, num in re.findall(r"([A-Z][a-z]?)([0-9]*)", formula):
        if elem:
            counts[elem] = counts.get(elem, 0) + (int(num) if num else 1)
    return counts


def audit_pubchem_and_stoichiometry() -> dict:
    queries = [
        ("glucose", "glucose"),
        ("1_3_propanediol", "1,3-propanediol"),
        ("artemisinic_acid", "artemisinic acid"),
        ("taxadiene", "taxa-4(5),11(12)-diene"),
        ("paclitaxel", "paclitaxel"),
    ]
    props = "MolecularFormula,MolecularWeight"
    species = []
    for label, name in queries:
        url = (
            "https://pubchem.ncbi.nlm.nih.gov/rest/pug/compound/name/"
            + urllib.parse.quote(name)
            + f"/property/{props}/JSON"
        )
        data = fetch_json(url)["PropertyTable"]["Properties"][0]
        formula = data["MolecularFormula"]
        mw = float(data["MolecularWeight"])
        counts = parse_formula(formula)
        c_atoms = counts.get("C", 0)
        h_atoms = counts.get("H", 0)
        o_atoms = counts.get("O", 0)
        n_atoms = counts.get("N", 0)
        # Degree of reduction per C (NH3 reference): (4C + H - 2O - 3N) / C
        gamma_per_c = (4.0 * c_atoms + h_atoms - 2.0 * o_atoms - 3.0 * n_atoms) / c_atoms
        species.append({
            "label": label,
            "cid": data["CID"],
            "formula": formula,
            "molecular_weight": mw,
            "c_atoms": c_atoms,
            "degree_of_reduction_per_C": round(gamma_per_c, 3),
        })

    glc = next(s for s in species if s["label"] == "glucose")
    yield_ceilings = []
    for s in species:
        if s["label"] == "glucose":
            continue
        # Carbon-limited max mol product per mol glucose = 6 / C_prod
        y_c_mol = glc["c_atoms"] / s["c_atoms"]
        y_c_mass = y_c_mol * (s["molecular_weight"] / glc["molecular_weight"])
        # Redox (degree of reduction) max C-fraction = min(1, gamma_glc / gamma_prod)
        # Total available electrons per mol glucose = 24; per mol product = C_prod * gamma_prod
        redox_e_prod = s["c_atoms"] * s["degree_of_reduction_per_C"]
        y_e_mol = (glc["c_atoms"] * glc["degree_of_reduction_per_C"]) / redox_e_prod
        y_e_mass = y_e_mol * (s["molecular_weight"] / glc["molecular_weight"])
        # Thermodynamic maximum cannot exceed min(carbon limit, redox limit)
        y_thermo_mass = min(y_c_mass, y_e_mass)
        yield_ceilings.append({
            "product": s["label"],
            "carbon_limit_g_per_g_glucose": round(y_c_mass, 4),
            "redox_limit_g_per_g_glucose": round(y_e_mass, 4),
            "stoichiometric_max_g_per_g_glucose": round(y_thermo_mass, 4),
            "limiting_constraint": "redox_NADPH_CO2_dump" if y_e_mass < y_c_mass else "carbon_conservation",
        })

    return {"species": species, "glucose_stoichiometric_yield_ceilings": yield_ceilings}


def main() -> int:
    crossref_hits = audit_crossref()
    stoich = audit_pubchem_and_stoichiometry()

    resolved = sum(1 for x in crossref_hits if x["status"] == "resolved")
    if resolved < 3 or len(stoich["species"]) != 5:
        raise RuntimeError("Live API verification failed.")

    summary = {
        "problem_id": "CHEM-10042",
        "crossref_resolved_dois": resolved,
        "crossref_hits": crossref_hits,
        "pubchem_stoichiometry_audit": stoich,
    }
    out_path = Path(__file__).with_name("jakeybakeypants-audit-chem-10042-results.json")
    out_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
