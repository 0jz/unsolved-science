#!/usr/bin/env python3
"""Live specification audit script for CHEM-10017 (catalytic all-carbon quaternary stereocenters).

Zero external dependencies (Python 3.12 stdlib only).
Queries:
  1. Crossref REST API for landmark all-carbon quaternary stereocenter catalysis reviews.
  2. PubChem PUG REST API for canonical natural-product targets bearing all-carbon quaternary centers.
  3. Deterministic Eyring ddG_act vs enantiomeric excess (ee) sensitivity & DFT-error ambiguity audit.
"""

from __future__ import annotations

import json
import math
import urllib.parse
import urllib.request
from pathlib import Path

R_GAS = 8.314462618         # J/(mol*K)
KCAL_TO_KJ = 4.184
USER_AGENT = "unsolved-science-spec-audit/1.0 (https://github.com/Okidoki9903/unsolved-science)"


def fetch_json(url: str, timeout: int = 20) -> dict:
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return json.loads(resp.read().decode("utf-8"))


def audit_crossref() -> list[dict]:
    dois = [
        "10.1038/nature14007",         # Quasdorf & Overman 2014 Nature (quaternary stereocenters)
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
        except Exception as exc:
            results.append({"doi": doi, "status": f"error: {exc}"})

    q_url = (
        "https://api.crossref.org/works?query="
        + urllib.parse.quote("all-carbon quaternary stereocenters catalytic enantioselective")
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


def audit_pubchem_quaternary_targets() -> list[dict]:
    targets = [
        ("camphor", 2537),
        ("paclitaxel", 36314),
        ("strychnine", 441071),
        ("morphine", 5288826),
    ]
    props = "MolecularFormula,MolecularWeight,AtomStereoCount"
    out = []
    for label, cid in targets:
        url = f"https://pubchem.ncbi.nlm.nih.gov/rest/pug/compound/cid/{cid}/property/{props}/JSON"
        data = fetch_json(url)["PropertyTable"]["Properties"][0]
        out.append({
            "label": label,
            "cid": data["CID"],
            "formula": data["MolecularFormula"],
            "molecular_weight": float(data["MolecularWeight"]),
            "atom_stereo_count": data.get("AtomStereoCount"),
        })
    return out


def compute_enantioselectivity_thermodynamics() -> dict:
    """Exact Eyring relation: er = exp(ddG / RT), ee = (er - 1)/(er + 1) = tanh(ddG / 2RT)."""
    ee_targets = [0.80, 0.90, 0.95, 0.98, 0.99]
    temps = [298.15, 233.15, 195.15]  # 25 C, -40 C, -78 C
    table = []
    for ee in ee_targets:
        er = (1.0 + ee) / (1.0 - ee)
        row = {"ee_pct": round(100.0 * ee, 1), "er_ratio": round(er, 2), "temps": {}}
        for t_k in temps:
            ddg_j = R_GAS * t_k * math.log(er)
            ddg_kcal = (ddg_j / 1000.0) / KCAL_TO_KJ
            row["temps"][f"{t_k}K"] = {
                "ddG_kJ_mol": round(ddg_j / 1000.0, 3),
                "ddG_kcal_mol": round(ddg_kcal, 3),
            }
        table.append(row)

    # Show what +/- 1.0 kcal/mol DFT uncertainty around ddG = 1.74 kcal/mol (90% ee at 298 K) produces
    center_kcal = 1.74
    dft_uncertainty_kcal = 1.0
    dft_band = {}
    for tag, val_kcal in [
        ("lower_0.74kcal", center_kcal - dft_uncertainty_kcal),
        ("nominal_1.74kcal", center_kcal),
        ("upper_2.74kcal", center_kcal + dft_uncertainty_kcal),
    ]:
        ddg_j = val_kcal * KCAL_TO_KJ * 1000.0
        ee_pred = math.tanh(ddg_j / (2.0 * R_GAS * 298.15))
        dft_band[tag] = {"ddG_kcal_mol": round(val_kcal, 2), "predicted_ee_pct_298K": round(100.0 * ee_pred, 2)}

    return {"ee_to_ddG_table": table, "dft_1kcal_uncertainty_band_298K": dft_band}


def main() -> int:
    crossref_hits = audit_crossref()
    pubchem_targets = audit_pubchem_quaternary_targets()
    ee_audit = compute_enantioselectivity_thermodynamics()

    resolved = sum(1 for x in crossref_hits if x["status"] == "resolved")
    if resolved < 1 or len(pubchem_targets) != 4:
        raise RuntimeError("Live API verification failed.")

    summary = {
        "problem_id": "CHEM-10017",
        "crossref_resolved_dois": resolved,
        "crossref_hits": crossref_hits,
        "pubchem_quaternary_targets": pubchem_targets,
        "enantioselectivity_thermodynamics": ee_audit,
    }
    out_path = Path(__file__).with_name("jakeybakeypants-audit-chem-10017-results.json")
    out_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
