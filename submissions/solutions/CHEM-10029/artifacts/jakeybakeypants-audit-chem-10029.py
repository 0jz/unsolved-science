#!/usr/bin/env python3
"""Live specification audit script for CHEM-10029 (ambient noble-gas compounds beyond xenon).

Zero external dependencies (Python 3.12 stdlib only).
Queries:
  1. Crossref REST API for landmark argon (matrix) and helium (113 GPa) compound papers.
  2. PubChem PUG REST Periodic Table JSON for Group 18 (He..Rn) ionization energies.
  3. Deterministic Eyring decomposition half-lives at 20 K (matrix) vs 298.15 K (ambient).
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
EV_TO_KJ_MOL = 96.48533212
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
        "10.1038/35022551",    # Khriachtchev et al. 2000 Nature (HArF stable argon compound)
        "10.1038/nchem.2716",  # Dong et al. 2017 Nat. Chem. (Na2He at high pressure)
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


def audit_pubchem_noble_gases() -> dict:
    url = "https://pubchem.ncbi.nlm.nih.gov/rest/pug/periodictable/JSON"
    raw = fetch_json(url)
    cols = raw["Table"]["Columns"]["Column"]
    rows = raw["Table"]["Row"]
    col_idx = {name: i for i, name in enumerate(cols)}

    noble_z = {2, 10, 18, 36, 54, 86, 118}
    noble_rows = []
    xe_ie = None
    for r in rows:
        cells = r["Cell"]
        z = int(cells[col_idx["AtomicNumber"]])
        if z in noble_z:
            ie_str = cells[col_idx["IonizationEnergy"]].strip()
            ie_ev = float(ie_str) if ie_str else None
            if z == 54:
                xe_ie = ie_ev
            noble_rows.append({
                "Z": z,
                "symbol": cells[col_idx["Symbol"]],
                "name": cells[col_idx["Name"]],
                "ionization_energy_eV": ie_ev,
            })

    for row in noble_rows:
        if row["ionization_energy_eV"] is not None and xe_ie is not None:
            delta_ev = row["ionization_energy_eV"] - xe_ie
            row["delta_IE_vs_Xe_eV"] = round(delta_ev, 3)
            row["delta_IE_vs_Xe_kJ_mol"] = round(delta_ev * EV_TO_KJ_MOL, 1)
    return {"xe_reference_IE_eV": xe_ie, "noble_gases": noble_rows}


def compute_eyring_decomposition_lifetimes() -> list[dict]:
    """Compare unimolecular decomposition t_1/2 at cryogenic 20 K vs ambient 298.15 K."""
    barriers_kj = [10.0, 20.0, 40.0, 75.0, 100.0]
    rows = []
    for dg_kj in barriers_kj:
        dg_j = dg_kj * 1000.0
        t_20k = (math.log(2.0) * H_PLANCK / (KB * 20.0)) * math.exp(min(700.0, dg_j / (R_GAS * 20.0)))
        t_298k = (math.log(2.0) * H_PLANCK / (KB * 298.15)) * math.exp(dg_j / (R_GAS * 298.15))
        rows.append({
            "dG_decomp_kJ_mol": dg_kj,
            "t_half_20K_s": "gt_1e100" if dg_j / (R_GAS * 20.0) > 230 else float(f"{t_20k:.3e}"),
            "t_half_298K_s": float(f"{t_298k:.3e}"),
            "t_half_298K_hours": round(t_298k / 3600.0, 5),
            "survives_24h_at_298K": t_298k >= 86400.0,
        })
    return rows


def main() -> int:
    crossref_hits = audit_crossref()
    noble_audit = audit_pubchem_noble_gases()
    eyring_audit = compute_eyring_decomposition_lifetimes()

    resolved = sum(1 for x in crossref_hits if x["status"] == "resolved")
    if resolved < 2 or len(noble_audit["noble_gases"]) != 7:
        raise RuntimeError("Live API verification failed.")

    summary = {
        "problem_id": "CHEM-10029",
        "crossref_resolved_dois": resolved,
        "crossref_hits": crossref_hits,
        "pubchem_noble_gas_ie_audit": noble_audit,
        "eyring_decomposition_lifetimes": eyring_audit,
    }
    out_path = Path(__file__).with_name("jakeybakeypants-audit-chem-10029-results.json")
    out_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
