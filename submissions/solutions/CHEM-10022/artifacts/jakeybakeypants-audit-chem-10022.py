#!/usr/bin/env python3
"""Live specification audit script for CHEM-10022 (dynamic covalent adaptive & self-healing materials).

Zero external dependencies (Python 3.12 stdlib only).
Queries:
  1. Crossref REST API for landmark vitrimer, constitutional dynamic & ambient self-healing studies.
  2. PubChem PUG REST API for canonical dynamic covalent exchange motifs.
  3. Deterministic Eyring bond-exchange relaxation time (creep vs ambient self-repair tradeoff).
"""

from __future__ import annotations

import json
import math
import time
import urllib.error
import urllib.parse
import urllib.request
from pathlib import Path

KB = 1.380649e-23
H_PLANCK = 6.62607015e-34
R_GAS = 8.314462618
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
        "10.1126/science.1212648",   # Montarnal et al. 2011 Science (Vitrimers)
        "10.1039/b616752g",          # Lehn 2007 Chem. Soc. Rev. (Constitutional dynamic chemistry)
        "10.1126/science.aat2975",   # Urban et al. 2018 Science (Ambient self-healing)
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


def audit_pubchem_dcc_motifs() -> list[dict]:
    queries = [
        ("cystamine_disulfide", "cystamine"),
        ("phenylboronic_acid", "phenylboronic acid"),
        ("maleimide", "maleimide"),
        ("furfuryl_alcohol", "furfuryl alcohol"),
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


def compute_eyring_creep_vs_healing() -> list[dict]:
    """Compute Eyring bond-exchange relaxation tau(T) = (h / kB*T) * exp(dG_act / RT)."""
    barriers_kj = [75.0, 85.0, 95.0, 105.0, 115.0]
    rows = []
    for dg_kj in barriers_kj:
        dg_j = dg_kj * 1000.0
        tau_298 = (H_PLANCK / (KB * 298.15)) * math.exp(dg_j / (R_GAS * 298.15))
        tau_423 = (H_PLANCK / (KB * 423.15)) * math.exp(dg_j / (R_GAS * 423.15))
        rows.append({
            "dG_exchange_kJ_mol": dg_kj,
            "tau_298K_s": float(f"{tau_298:.3e}"),
            "tau_298K_hours": round(tau_298 / 3600.0, 4),
            "tau_298K_days": round(tau_298 / 86400.0, 3),
            "tau_423K_s": round(tau_423, 3),
            "ambient_heal_within_24h": tau_298 <= 86400.0,
            "creep_resistant_over_1day": tau_298 >= 86400.0,
        })
    return rows


def main() -> int:
    crossref_hits = audit_crossref()
    pubchem_motifs = audit_pubchem_dcc_motifs()
    eyring_tradeoff = compute_eyring_creep_vs_healing()

    resolved = sum(1 for x in crossref_hits if x["status"] == "resolved")
    if resolved < 3 or len(pubchem_motifs) != 4:
        raise RuntimeError("Live API verification failed.")

    summary = {
        "problem_id": "CHEM-10022",
        "crossref_resolved_dois": resolved,
        "crossref_hits": crossref_hits,
        "pubchem_dcc_motifs": pubchem_motifs,
        "eyring_creep_vs_healing_audit": eyring_tradeoff,
    }
    out_path = Path(__file__).with_name("jakeybakeypants-audit-chem-10022-results.json")
    out_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
