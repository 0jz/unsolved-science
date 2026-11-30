#!/usr/bin/env python3
"""Live specification audit script for CHEM-10031 (industrial synthesis & purification of HEAs).

Zero external dependencies (Python 3.12 stdlib only).
Queries:
  1. Crossref REST API for foundational HEA papers (Yeh 2004, Cantor 2004, George/Raabe/Ritchie 2019).
  2. PubChem PUG REST Periodic Table JSON for Cantor (CrMnFeCoNi) & Refractory (TiZrNbMoTaW) elements.
  3. Deterministic configurational entropy & melting/boiling-point incompatibility audit.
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
        "10.1002/adem.200300567",      # Yeh et al. 2004 Adv. Eng. Mater.
        "10.1016/j.msea.2003.10.257",  # Cantor et al. 2004 Mater. Sci. Eng. A
        "10.1038/s41578-019-0121-4",   # George, Raabe, Ritchie 2019 Nat. Rev. Mater.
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


def audit_pubchem_hea_elements() -> dict:
    url = "https://pubchem.ncbi.nlm.nih.gov/rest/pug/periodictable/JSON"
    raw = fetch_json(url)
    cols = raw["Table"]["Columns"]["Column"]
    rows = raw["Table"]["Row"]
    col_idx = {name: i for i, name in enumerate(cols)}

    # Elements for Cantor (Cr, Mn, Fe, Co, Ni) and Refractory HEAs (Ti, Zr, Nb, Mo, Ta, W)
    target_z = {22, 24, 25, 26, 27, 28, 40, 41, 42, 73, 74}
    elements = {}
    melt_col = col_idx.get("MeltingPoint")
    boil_col = col_idx.get("BoilingPoint")
    mass_col = col_idx.get("AtomicMass") or col_idx.get("AtomicWeight")

    for r in rows:
        cells = r["Cell"]
        z = int(cells[col_idx["AtomicNumber"]])
        if z in target_z:
            sym = cells[col_idx["Symbol"]]
            tm_str = cells[melt_col].strip() if melt_col is not None else ""
            tb_str = cells[boil_col].strip() if boil_col is not None else ""
            elements[sym] = {
                "Z": z,
                "name": cells[col_idx["Name"]],
                "atomic_mass": float(cells[mass_col]) if mass_col is not None else None,
                "melting_point_K": float(tm_str) if tm_str else None,
                "boiling_point_K": float(tb_str) if tb_str else None,
            }

    cantor_syms = ["Cr", "Mn", "Fe", "Co", "Ni"]
    refractory_syms = ["Ti", "Zr", "Nb", "Mo", "Ta", "W"]

    def analyze_alloy(name: str, syms: list[str]) -> dict:
        tms = [elements[s]["melting_point_K"] for s in syms]
        tbs = [elements[s]["boiling_point_K"] for s in syms]
        n = len(syms)
        s_mix = R_GAS * math.log(n)
        t_max_melt = max(tms)
        t_min_boil = min(tbs)
        return {
            "alloy": name,
            "n_components": n,
            "ideal_config_entropy_J_mol_K": round(s_mix, 3),
            "ideal_config_entropy_in_R": round(math.log(n), 3),
            "min_Tm_K": min(tms),
            "max_Tm_K": t_max_melt,
            "melting_spread_dTm_K": round(t_max_melt - min(tms), 1),
            "min_Tb_K": t_min_boil,
            "max_Tm_exceeds_min_Tb": t_max_melt > t_min_boil,
            "Tm_over_Tb_gap_K": round(t_max_melt - t_min_boil, 1),
        }

    return {
        "elements": elements,
        "alloy_thermal_compatibility": [
            analyze_alloy("Cantor_CrMnFeCoNi", cantor_syms),
            analyze_alloy("Refractory_TiZrNbMoTaW", refractory_syms),
        ],
    }


def main() -> int:
    crossref_hits = audit_crossref()
    hea_audit = audit_pubchem_hea_elements()

    resolved = sum(1 for x in crossref_hits if x["status"] == "resolved")
    if resolved < 3 or len(hea_audit["elements"]) != 11:
        raise RuntimeError("Live API verification failed.")

    summary = {
        "problem_id": "CHEM-10031",
        "crossref_resolved_dois": resolved,
        "crossref_hits": crossref_hits,
        "hea_elements_and_melting_audit": hea_audit,
    }
    out_path = Path(__file__).with_name("jakeybakeypants-audit-chem-10031-results.json")
    out_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
