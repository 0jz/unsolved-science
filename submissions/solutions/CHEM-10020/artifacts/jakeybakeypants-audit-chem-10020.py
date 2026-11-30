#!/usr/bin/env python3
"""Live specification audit script for CHEM-10020 (ML reaction prediction from molecular graphs).

Zero external dependencies (Python 3.12 stdlib only).
Queries:
  1. Crossref REST API for landmark ML reaction-performance & selectivity prediction papers.
  2. PubChem PUG REST API comparing ConnectivitySMILES vs IsomericSMILES for stereoisomer pairs.
  3. Deterministic graph-collision & Curtin-Hammett selectivity-sensitivity calculation.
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
KCAL_TO_KJ = 4.184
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
        "10.1126/science.aar5169",        # Ahneman et al. 2018 Science (Buchwald-Hartwig ML)
        "10.1021/acscentsci.9b00576",     # Schwaller et al. 2019 ACS Cent. Sci. (Molecular Transformer)
        "10.1126/science.aau5631",        # Zahrt et al. 2019 Science (3D conformer descriptors for ee)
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


def audit_pubchem_graph_collisions() -> dict:
    """Verify identical 2D ConnectivitySMILES across stereoisomers giving distinct products."""
    pairs = [
        ("R_BINOL", "(R)-(+)-1,1'-Bi(2-naphthol)"),
        ("S_BINOL", "(S)-(-)-1,1'-Bi(2-naphthol)"),
        ("E_2_butene", "(2E)-but-2-ene"),
        ("Z_2_butene", "(2Z)-but-2-ene"),
    ]
    props = "MolecularFormula,MolecularWeight,ConnectivitySMILES,IsomericSMILES"
    records = []
    for label, name in pairs:
        url = (
            "https://pubchem.ncbi.nlm.nih.gov/rest/pug/compound/name/"
            + urllib.parse.quote(name)
            + f"/property/{props}/JSON"
        )
        data = fetch_json(url)["PropertyTable"]["Properties"][0]
        records.append({
            "label": label,
            "cid": data["CID"],
            "formula": data["MolecularFormula"],
            "connectivity_smiles": data.get("ConnectivitySMILES") or data.get("CanonicalSMILES"),
            "isomeric_smiles": data.get("IsomericSMILES") or data.get("SMILES"),
        })

    by_label = {r["label"]: r for r in records}
    binol_2d_identical = (
        by_label["R_BINOL"]["connectivity_smiles"] == by_label["S_BINOL"]["connectivity_smiles"]
    )
    butene_2d_identical = (
        by_label["E_2_butene"]["connectivity_smiles"] == by_label["Z_2_butene"]["connectivity_smiles"]
    )
    return {
        "records": records,
        "binol_R_S_2d_connectivity_identical": binol_2d_identical,
        "butene_E_Z_2d_connectivity_identical": butene_2d_identical,
    }


def compute_selectivity_and_ood_sensitivity() -> dict:
    """Quantify Bayes/indistinguishability ceiling when 2D graph collapses stereoisomers + Curtin-Hammett."""
    # If a 2D graph collides two opposite stereoisomers (e.g. R vs S catalyst, or E vs Z diene),
    # a purely 2D-graph classifier achieves at most 50.0% accuracy on stereochemical outcome.
    # Also compute Curtin-Hammett selectivity loss across missing 3D/solvent ddG perturbations.
    perturbations_kcal = [0.0, 0.5, 1.0, 1.5, 2.0, 2.5]
    curtin_hammett = []
    for ddg_kcal in perturbations_kcal:
        ddg_j = ddg_kcal * KCAL_TO_KJ * 1000.0
        er = math.exp(ddg_j / (R_GAS * T_REF))
        ee_pct = 100.0 * math.tanh(ddg_j / (2.0 * R_GAS * T_REF))
        curtin_hammett.append({
            "ddG_missing_3D_or_solvent_kcal_mol": ddg_kcal,
            "er_at_298K": round(er, 2),
            "ee_pct_at_298K": round(ee_pct, 2),
        })
    return {
        "pure_2D_graph_stereoisomer_collision_accuracy_ceiling_pct": 50.0,
        "curtin_hammett_298K": curtin_hammett,
    }


def main() -> int:
    crossref_hits = audit_crossref()
    pubchem_collisions = audit_pubchem_graph_collisions()
    sensitivity = compute_selectivity_and_ood_sensitivity()

    resolved = sum(1 for x in crossref_hits if x["status"] == "resolved")
    if resolved < 3 or not (
        pubchem_collisions["binol_R_S_2d_connectivity_identical"]
        and pubchem_collisions["butene_E_Z_2d_connectivity_identical"]
    ):
        raise RuntimeError("Live API verification or graph collision check failed.")

    summary = {
        "problem_id": "CHEM-10020",
        "crossref_resolved_dois": resolved,
        "crossref_hits": crossref_hits,
        "pubchem_2d_graph_collisions": pubchem_collisions,
        "selectivity_and_graph_ceiling_audit": sensitivity,
    }
    out_path = Path(__file__).with_name("jakeybakeypants-audit-chem-10020-results.json")
    out_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
