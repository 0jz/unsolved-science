#!/usr/bin/env python3
"""Live specification audit script for CHEM-10030 (bypassing critical rare-earth metals in catalysis).

Zero external dependencies (Python 3.12 stdlib only).
Queries:
  1. Crossref REST API for base-metal redox-ligand catalysis & ceria promoter catalysis literature.
  2. PubChem PUG REST Periodic Table JSON for REE (La, Ce), PGM (Rh, Pd, Ir, Pt), and 3d base metals.
  3. Deterministic crustal-abundance inversion & Sabatier volcano TOF-penalty audit.
"""

from __future__ import annotations

import json
import math
import time
import urllib.error
import urllib.parse
import urllib.request
from pathlib import Path

KB_EV_K = 8.617333262e-5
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
        "10.1126/science.1183281",     # Chirik & Wieghardt 2010 Science (Radical ligands / base-metal catalysts)
        "10.1080/01614949608006464",   # Trovarelli 1996 Catal. Rev. (Ceria / CeO2 catalytic properties)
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


def audit_pubchem_catalyst_metals() -> list[dict]:
    url = "https://pubchem.ncbi.nlm.nih.gov/rest/pug/periodictable/JSON"
    raw = fetch_json(url)
    cols = raw["Table"]["Columns"]["Column"]
    rows = raw["Table"]["Row"]
    col_idx = {name: i for i, name in enumerate(cols)}

    # Standard CRC / Rudnick-Gao crustal abundance (ppm by mass) for audited catalyst metals
    crustal_ppm = {
        25: ("3d_base", 950.0),      # Mn
        26: ("3d_base", 56300.0),    # Fe
        27: ("3d_base", 25.0),       # Co (critical battery metal)
        28: ("3d_base", 84.0),       # Ni
        29: ("3d_base", 60.0),       # Cu
        45: ("PGM_critical", 0.001), # Rh
        46: ("PGM_critical", 0.015), # Pd
        57: ("REE", 39.0),           # La
        58: ("REE", 66.5),           # Ce
        77: ("PGM_critical", 0.001), # Ir
        78: ("PGM_critical", 0.005), # Pt
    }
    mass_col = col_idx.get("AtomicMass") or col_idx.get("AtomicWeight") or col_idx.get("Mass")
    out = []
    for r in rows:
        cells = r["Cell"]
        z = int(cells[col_idx["AtomicNumber"]])
        if z in crustal_ppm:
            cls, ppm = crustal_ppm[z]
            out.append({
                "Z": z,
                "symbol": cells[col_idx["Symbol"]],
                "name": cells[col_idx["Name"]],
                "atomic_mass": float(cells[mass_col]) if mass_col is not None else None,
                "metal_class": cls,
                "crustal_abundance_ppm": ppm,
                "abundance_ratio_vs_Ce": round(ppm / 66.5, 6),
            })
    return out


def compute_sabatier_volcano_penalty() -> list[dict]:
    """Compute Sabatier TOF attenuation exp(-|dE - dE_opt| / (kB * T)) at 298.15 K and 673.15 K."""
    offsets_ev = [0.0, 0.15, 0.25, 0.40, 0.60]
    rows = []
    for de in offsets_ev:
        att_298 = math.exp(-de / (KB_EV_K * 298.15))
        att_673 = math.exp(-de / (KB_EV_K * 673.15))
        rows.append({
            "binding_offset_eV": de,
            "TOF_factor_298K": float(f"{att_298:.3e}"),
            "TOF_factor_673K": float(f"{att_673:.3e}"),
        })
    return rows


def main() -> int:
    crossref_hits = audit_crossref()
    metals = audit_pubchem_catalyst_metals()
    sabatier = compute_sabatier_volcano_penalty()

    resolved = sum(1 for x in crossref_hits if x["status"] == "resolved")
    if resolved < 2 or len(metals) != 11:
        raise RuntimeError("Live API verification failed.")

    summary = {
        "problem_id": "CHEM-10030",
        "crossref_resolved_dois": resolved,
        "crossref_hits": crossref_hits,
        "pubchem_catalyst_metals_abundance": metals,
        "sabatier_volcano_penalty": sabatier,
    }
    out_path = Path(__file__).with_name("jakeybakeypants-audit-chem-10030-results.json")
    out_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
