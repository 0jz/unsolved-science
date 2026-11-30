#!/usr/bin/env python3
"""Live specification audit script for CHEM-10034 (amplification-free single-molecule detection).

Zero external dependencies (Python 3.12 stdlib only).
Queries:
  1. Crossref REST API for landmark nanopore, SERS, and iSCAT single-molecule detection papers.
  2. PubChem PUG REST API for canonical non-fluorescent small-molecule clinical analytes.
  3. Deterministic Smoluchowski arrival-time limit & serum-albumin interferent collision rate.
"""

from __future__ import annotations

import json
import math
import time
import urllib.error
import urllib.parse
import urllib.request
from pathlib import Path

NA = 6.02214076e23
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
        "10.1073/pnas.93.24.13770",    # Kasianowicz et al. 1996 PNAS (Nanopore single-molecule)
        "10.1126/science.275.5303.1102", # Nie & Emory 1997 Science (Single-molecule SERS)
        "10.1126/science.aar5839",     # Young et al. 2018 Science (iSCAT mass photometry)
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


def audit_pubchem_small_analytes() -> list[dict]:
    queries = [
        ("glucose", "glucose"),
        ("cortisol", "cortisol"),
        ("urea", "urea"),
        ("creatinine", "creatinine"),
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
            "molecular_weight_Da": float(data["MolecularWeight"]),
            "tpsa_A2": data.get("TPSA"),
        })
    return out


def compute_smoluchowski_transport_and_interferents() -> dict:
    """Planar nano-sensor capture rate k_arr = 2 * pi * D * r_c * N_A * C (s^-1) for r_c = 10 nm."""
    r_c_m = 10.0e-9
    d_small = 5.0e-10   # m^2/s (~300 Da small molecule in serum)
    d_protein = 6.0e-11 # m^2/s (~66.5 kDa HSA protein)

    # Human serum albumin ~40 g/L (~600 uM) background interferent
    c_hsa_m3 = 6.0e-4 * 1000.0  # mol/m^3
    k_hsa_s_inv = 2.0 * math.pi * d_protein * r_c_m * NA * c_hsa_m3

    concs_m = [1.0e-6, 1.0e-9, 1.0e-12, 1.0e-15, 1.0e-18]
    rows = []
    for c_m in concs_m:
        c_m3 = c_m * 1000.0
        rate_small = 2.0 * math.pi * d_small * r_c_m * NA * c_m3
        rate_prot = 2.0 * math.pi * d_protein * r_c_m * NA * c_m3
        wait_small_s = 1.0 / rate_small
        wait_prot_s = 1.0 / rate_prot
        rows.append({
            "analyte_conc_M": c_m,
            "small_mol_wait_time_s": round(wait_small_s, 4) if wait_small_s < 1000 else float(f"{wait_small_s:.3e}"),
            "small_mol_wait_hours": round(wait_small_s / 3600.0, 4),
            "protein_wait_hours": round(wait_prot_s / 3600.0, 4),
            "serum_albumin_interferents_per_target_hit": float(f"{k_hsa_s_inv / rate_small:.3e}"),
        })

    return {
        "sensor_capture_radius_nm": 10.0,
        "serum_albumin_collision_rate_Hz": float(f"{k_hsa_s_inv:.3e}"),
        "concentration_sweep": rows,
    }


def main() -> int:
    crossref_hits = audit_crossref()
    analytes = audit_pubchem_small_analytes()
    transport = compute_smoluchowski_transport_and_interferents()

    resolved = sum(1 for x in crossref_hits if x["status"] == "resolved")
    if resolved < 3 or len(analytes) != 4:
        raise RuntimeError("Live API verification failed.")

    summary = {
        "problem_id": "CHEM-10034",
        "crossref_resolved_dois": resolved,
        "crossref_hits": crossref_hits,
        "pubchem_small_analytes": analytes,
        "smoluchowski_transport_audit": transport,
    }
    out_path = Path(__file__).with_name("jakeybakeypants-audit-chem-10034-results.json")
    out_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
