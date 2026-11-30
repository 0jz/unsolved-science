#!/usr/bin/env python3
"""Live specification audit script for CHEM-10037 (AI automation of LC-MS-NMR trace unknown ID).

Zero external dependencies (Python 3.12 stdlib only).
Queries:
  1. Crossref REST API for Schymanski HRMS confidence levels & SIRIUS/CANOPUS ML MS/MS benchmarks.
  2. PubChem PUG REST API for exact-mass formula isomer counts (zero mass difference!).
  3. Deterministic trace-concentration (1 ppb) vs LC-MS / 2D-NMR sensitivity-gap calculation.
"""

from __future__ import annotations

import json
import time
import urllib.error
import urllib.parse
import urllib.request
from pathlib import Path

USER_AGENT = "unsolved-science-spec-audit/1.0 (mailto:audit@unsolvedscience.org)"


def fetch_json(url: str, timeout: int = 25) -> dict:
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
        "10.1021/es5002105",           # Schymanski et al. 2014 ES&T (HRMS confidence levels)
        "10.1038/s41592-019-0344-8",   # Duhrkop et al. 2019 Nat. Methods (SIRIUS 4)
        "10.1038/s41587-020-0740-8",   # Duhrkop et al. 2021 Nat. Biotechnol. (CANOPUS)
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


def audit_pubchem_isomer_degeneracy() -> list[dict]:
    """Query exact CID count sharing identical monoisotopic mass (formula) in PubChem."""
    formulas = [
        ("acetaminophen_class", "C8H9NO2", 151.0633),
        ("nicotine_class", "C10H14N2", 162.1157),
        ("bisphenol_A_class", "C15H16O2", 228.1150),
        ("PFOA_class", "C8HF15O2", 413.9737),
    ]
    out = []
    for label, formula, exact_mass in formulas:
        url = f"https://pubchem.ncbi.nlm.nih.gov/rest/pug/compound/fastformula/{formula}/cids/JSON"
        cids = fetch_json(url)["IdentifierList"]["CID"]
        out.append({
            "label": label,
            "formula": formula,
            "exact_monoisotopic_Da": exact_mass,
            "pubchem_isobaric_isomer_count": len(cids),
            "sample_cid": cids[0],
        })
    return out


def compute_lc_ms_nmr_sensitivity_gap() -> dict:
    """Compare molarity at 1 ppb trace level vs typical LC-HRMS and 600 MHz cryoprobe 2D-NMR LOD."""
    mw_g_mol = 300.0
    trace_1ppb_g_l = 1.0e-6  # 1 ug/L = 1 ppb
    conc_1ppb_m = trace_1ppb_g_l / mw_g_mol  # 3.33e-9 M = 3.33 nM
    # Typical LC-HRMS injection: 10 uL -> 33.3 fmol (well above ~0.1-1 fmol Orbitrap LOD)
    # Typical 600 MHz cryoprobe 1H-13C HSQC 2D NMR in 500 uL tube requires ~20 uM = 10 nmol
    nmr_min_conc_m = 2.0e-5  # 20 uM
    nmr_tube_vol_l = 5.0e-4  # 500 uL
    nmr_min_moles = nmr_min_conc_m * nmr_tube_vol_l  # 10 nmol
    required_sample_vol_ml = (nmr_min_moles / conc_1ppb_m) * 1000.0
    return {
        "assumed_contaminant_MW_Da": mw_g_mol,
        "trace_1ppb_molarity_nM": round(conc_1ppb_m * 1e9, 2),
        "lc_hrms_10uL_injection_fmol": round(conc_1ppb_m * 1e-5 * 1e15, 2),
        "nmr_2d_hsqc_lod_uM": round(nmr_min_conc_m * 1e6, 1),
        "nmr_to_1ppb_concentration_gap_factor": round(nmr_min_conc_m / conc_1ppb_m, 1),
        "raw_1ppb_volume_needed_for_10nmol_NMR_L": round(required_sample_vol_ml / 1000.0, 2),
    }


def main() -> int:
    crossref_hits = audit_crossref()
    isomers = audit_pubchem_isomer_degeneracy()
    sensitivity = compute_lc_ms_nmr_sensitivity_gap()

    resolved = sum(1 for x in crossref_hits if x["status"] == "resolved")
    if resolved < 3 or len(isomers) != 4:
        raise RuntimeError("Live API verification failed.")

    summary = {
        "problem_id": "CHEM-10037",
        "crossref_resolved_dois": resolved,
        "crossref_hits": crossref_hits,
        "pubchem_exact_mass_isomer_counts": isomers,
        "lc_ms_nmr_sensitivity_gap": sensitivity,
    }
    out_path = Path(__file__).with_name("jakeybakeypants-audit-chem-10037-results.json")
    out_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
