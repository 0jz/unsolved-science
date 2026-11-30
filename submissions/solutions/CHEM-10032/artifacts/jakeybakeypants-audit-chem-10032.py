#!/usr/bin/env python3
"""Live specification audit script for CHEM-10032 (industrial hydrolytic stability of MOFs).

Zero external dependencies (Python 3.12 stdlib only).
Queries:
  1. Crossref REST API for landmark MOF water-stability & industrial deployment papers.
  2. PubChem PUG REST API for canonical MOF organic linkers (BDC, HMeIm, triazole, BTC).
  3. Deterministic Henderson-Hasselbalch protonation & OH- displacement window across pH 1..13.
"""

from __future__ import annotations

import json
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
        "10.1021/ja8057953",        # Cavka et al. 2008 JACS (UiO-66 Zr-MOF)
        "10.1021/cr5002589",        # Burtch, Jasuja, Walton 2014 Chem. Rev. (Water stability in MOFs)
        "10.1126/science.abi7281",  # Lin et al. 2021 Science (CALF-20 humid flue-gas CO2)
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


def audit_pubchem_linkers() -> list[dict]:
    queries = [
        ("terephthalic_acid_BDC", "terephthalic acid"),
        ("2_methylimidazole_HMeIm", "2-methylimidazole"),
        ("1_2_4_triazole_CALF20", "1,2,4-triazole"),
        ("trimesic_acid_BTC", "trimesic acid"),
    ]
    props = "MolecularFormula,MolecularWeight,TPSA,HBondDonorCount,HBondAcceptorCount"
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


def compute_ph_hydrolysis_driving_force() -> list[dict]:
    """Compare acid-protonation vs alkaline-OH- competition for carboxylate vs imidazolate MOFs."""
    # Carboxylate (BDC/BTC typical pKa2 ~ 4.2), Imidazolate (ZIF-8 NH deprotonation pKa ~ 14.2)
    pka_carb = 4.2
    pka_im = 14.2
    rows = []
    for ph in (1.0, 3.0, 5.0, 7.0, 9.0, 11.0, 13.0):
        frac_prot_carb = 1.0 / (1.0 + 10.0 ** (ph - pka_carb))
        frac_prot_im = 1.0 / (1.0 + 10.0 ** (ph - pka_im))
        oh_m = 10.0 ** (ph - 14.0)
        rows.append({
            "pH": ph,
            "carboxylate_protonated_pct": round(100.0 * frac_prot_carb, 4),
            "imidazolate_protonated_pct": round(100.0 * frac_prot_im, 6),
            "hydroxide_conc_M": float(f"{oh_m:.1e}"),
        })
    return rows


def main() -> int:
    crossref_hits = audit_crossref()
    linkers = audit_pubchem_linkers()
    ph_audit = compute_ph_hydrolysis_driving_force()

    resolved = sum(1 for x in crossref_hits if x["status"] == "resolved")
    if resolved < 3 or len(linkers) != 4:
        raise RuntimeError("Live API verification failed.")

    summary = {
        "problem_id": "CHEM-10032",
        "crossref_resolved_dois": resolved,
        "crossref_hits": crossref_hits,
        "pubchem_mof_linkers": linkers,
        "ph_hydrolysis_driving_force": ph_audit,
    }
    out_path = Path(__file__).with_name("jakeybakeypants-audit-chem-10032-results.json")
    out_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
