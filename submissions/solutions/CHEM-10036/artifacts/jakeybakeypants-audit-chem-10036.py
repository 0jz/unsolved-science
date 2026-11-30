#!/usr/bin/env python3
"""Live specification audit script for CHEM-10036 (in operando pressure & material gaps).

Zero external dependencies (Python 3.12 stdlib only).
Queries:
  1. Crossref REST API for landmark AP-XPS, ETEM, and reaction-driven restructuring papers.
  2. PubChem PUG REST API for canonical catalytic reactant gases (CO, O2, NH3, CH4).
  3. Deterministic Hertz-Knudsen collision flux & electron gas-attenuation length across 10^-8..10^6 Pa.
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
        "10.1016/j.surfrep.2008.01.001", # Salmeron & Schlogl 2008 Surf. Sci. Rep. (AP-XPS)
        "10.1126/science.1069325",       # Hansen et al. 2002 Science (ETEM dynamic Cu/ZnO)
        "10.1126/science.1164170",       # Tao et al. 2008 Science (AP-XPS core-shell restructuring)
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


def audit_pubchem_gases() -> list[dict]:
    cids = [
        ("CO", 281),
        ("O2", 977),
        ("NH3", 222),
        ("CH4", 297),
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
            "molecular_weight_g_mol": float(data["MolecularWeight"]),
        })
    return out


def compute_pressure_gap_physics(mw_co_g_mol: float) -> list[dict]:
    """Compute Hertz-Knudsen CO flux (ML/s) and 500 eV electron gas attenuation length at 500 K."""
    t_k = 500.0
    m_kg = (mw_co_g_mol * 1e-3) / NA
    site_density_m2 = 1.0e19   # ~1e15 cm^-2 surface metal atoms
    sigma_e_m2 = 1.5e-20       # ~1.5e-16 cm^2 total electron-CO scattering cross-section (~500 eV)

    pressures_pa = [
        ("UHV_1e-10_mbar", 1.0e-8),
        ("AP_XPS_1_mbar", 100.0),
        ("ETEM_10_mbar", 1000.0),
        ("Ambient_1_bar", 1.0e5),
        ("Industrial_20_bar", 2.0e6),
    ]
    rows = []
    for label, p_pa in pressures_pa:
        flux_m2_s = p_pa / math.sqrt(2.0 * math.pi * m_kg * KB * t_k)
        ml_per_s = flux_m2_s / site_density_m2
        n_gas_m3 = p_pa / (KB * t_k)
        mfp_m = 1.0 / (n_gas_m3 * sigma_e_m2)
        rows.append({
            "regime": label,
            "pressure_Pa": p_pa,
            "CO_monolayers_per_s": float(f"{ml_per_s:.3e}"),
            "electron_500eV_mfp_mm": float(f"{mfp_m * 1000.0:.3e}"),
        })
    return rows


def main() -> int:
    crossref_hits = audit_crossref()
    gases = audit_pubchem_gases()
    mw_co = next(g["molecular_weight_g_mol"] for g in gases if g["label"] == "CO")
    pressure_gap = compute_pressure_gap_physics(mw_co)

    resolved = sum(1 for x in crossref_hits if x["status"] == "resolved")
    if resolved < 3 or len(gases) != 4:
        raise RuntimeError("Live API verification failed.")

    summary = {
        "problem_id": "CHEM-10036",
        "crossref_resolved_dois": resolved,
        "crossref_hits": crossref_hits,
        "pubchem_probe_gases": gases,
        "pressure_gap_audit_500K": pressure_gap,
    }
    out_path = Path(__file__).with_name("jakeybakeypants-audit-chem-10036-results.json")
    out_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
