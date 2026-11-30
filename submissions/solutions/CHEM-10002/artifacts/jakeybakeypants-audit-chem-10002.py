#!/usr/bin/env python3
"""Live specification audit script for CHEM-10002 (trans-actinide relativistic chemistry).

Zero external dependencies (Python 3.12 stdlib only).
Queries:
  1. Crossref REST API for seminal trans-actinide relativistic chemistry reviews & experiments.
  2. PubChem PUG REST Periodic Table JSON for trans-actinide (Z=104..118) data completeness.
  3. Deterministic Dirac-Sommerfeld vs non-relativistic hydrogenic scaling across Z=104..118.
"""

from __future__ import annotations

import json
import math
import urllib.parse
import urllib.request
from pathlib import Path

# CODATA 2022 fundamental physical constants
ALPHA = 7.2973525643e-3
ME_C2_EV = 510998.95069
RYDBERG_EV = 13.605693122990
KCAL_MOL_TO_EV = 0.0433641153

USER_AGENT = "unsolved-science-spec-audit/1.0 (https://github.com/Okidoki9903/unsolved-science)"


def fetch_json(url: str, timeout: int = 20) -> dict:
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return json.loads(resp.read().decode("utf-8"))


def dirac_sommerfeld_ev(z: int, n: int, kappa: int) -> float:
    """Exact Dirac-Sommerfeld bound-state energy (in eV) for point nucleus of charge Z."""
    za = z * ALPHA
    gamma_k = math.sqrt(kappa * kappa - za * za)
    denom = (n - abs(kappa) + gamma_k) ** 2
    return ME_C2_EV * ((1.0 + (za * za) / denom) ** (-0.5) - 1.0)


def nonrel_hydrogenic_ev(z: int, n: int) -> float:
    """Non-relativistic Bohr energy (in eV) for nuclear charge Z and principal quantum number n."""
    return -RYDBERG_EV * (z * z) / (n * n)


def audit_crossref() -> list[dict]:
    dois = [
        "10.1021/cr200042e",    # Pyykko 2011/2012 Chem. Rev.
        "10.1038/nature05761",  # Eichler et al. 2007 Nature (element 112 / Cn)
        "10.1038/nature14342",  # Sato et al. 2015 Nature (lawrencium IP)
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

    # Live keyword search for recent relativistic transactinide reviews
    q_url = (
        "https://api.crossref.org/works?query="
        + urllib.parse.quote("relativistic quantum chemistry superheavy elements transactinides")
        + "&rows=3&select=DOI,title,issued,is-referenced-by-count,container-title"
    )
    search_items = fetch_json(q_url)["message"]["items"]
    for item in search_items:
        results.append({
            "doi": item.get("DOI"),
            "title": (item.get("title") or [""])[0],
            "container": (item.get("container-title") or [""])[0],
            "year": (item.get("issued", {}).get("date-parts") or [[None]])[0][0],
            "is_referenced_by_count": item.get("is-referenced-by-count"),
            "status": "search_hit",
        })
    return results


def audit_pubchem_transactinides() -> dict:
    url = "https://pubchem.ncbi.nlm.nih.gov/rest/pug/periodictable/JSON"
    raw = fetch_json(url)
    cols = raw["Table"]["Columns"]["Column"]
    rows = raw["Table"]["Row"]
    col_idx = {name: i for i, name in enumerate(cols)}

    transactinides = []
    missing_ie = 0
    missing_en = 0
    missing_ox = 0
    for r in rows:
        cells = r["Cell"]
        z = int(cells[col_idx["AtomicNumber"]])
        if 104 <= z <= 118:
            ie = cells[col_idx["IonizationEnergy"]].strip()
            en = cells[col_idx["Electronegativity"]].strip()
            ox = cells[col_idx["OxidationStates"]].strip()
            if not ie:
                missing_ie += 1
            if not en:
                missing_en += 1
            if not ox:
                missing_ox += 1
            transactinides.append({
                "Z": z,
                "symbol": cells[col_idx["Symbol"]],
                "name": cells[col_idx["Name"]],
                "standard_state": cells[col_idx["StandardState"]],
                "ionization_energy_eV": ie or None,
                "electronegativity": en or None,
                "oxidation_states": ox or None,
            })

    return {
        "count_z104_to_z118": len(transactinides),
        "missing_ionization_energy": missing_ie,
        "missing_electronegativity": missing_en,
        "missing_oxidation_states": missing_ox,
        "elements": transactinides,
    }


def compute_relativistic_benchmarks() -> list[dict]:
    targets = [
        (104, "Rf"),
        (106, "Sg"),
        (112, "Cn"),
        (114, "Fl"),
        (118, "Og"),
    ]
    out = []
    for z, sym in targets:
        za = z * ALPHA
        lorentz_gamma = (1.0 - za * za) ** -0.5
        e1s_dirac = dirac_sommerfeld_ev(z, 1, -1)
        e1s_nr = nonrel_hydrogenic_ev(z, 1)
        e2p12 = dirac_sommerfeld_ev(z, 2, 1)
        e2p32 = dirac_sommerfeld_ev(z, 2, -2)
        so_2p_ev = e2p32 - e2p12
        rel_1s_shift_ev = e1s_dirac - e1s_nr
        # 2s vs 2p1/2 are degenerate in pure Dirac-Coulomb; 2s vs 2p3/2 splitting is pure SO
        out.append({
            "Z": z,
            "symbol": sym,
            "Z_alpha": round(za, 6),
            "lorentz_gamma_1s": round(lorentz_gamma, 6),
            "E_1s_nonrel_eV": round(e1s_nr, 2),
            "E_1s_dirac_eV": round(e1s_dirac, 2),
            "rel_1s_stabilization_eV": round(abs(rel_1s_shift_ev), 2),
            "rel_1s_stabilization_pct": round(100.0 * abs(rel_1s_shift_ev) / abs(e1s_nr), 3),
            "SO_2p_splitting_eV": round(so_2p_ev, 2),
            "SO_2p_over_chemical_accuracy": round(so_2p_ev / KCAL_MOL_TO_EV, 1),
        })
    return out


def main() -> int:
    crossref_hits = audit_crossref()
    pubchem_audit = audit_pubchem_transactinides()
    rel_calc = compute_relativistic_benchmarks()

    resolved_dois = sum(1 for x in crossref_hits if x["status"] == "resolved")
    if resolved_dois < 2 or pubchem_audit["count_z104_to_z118"] != 15:
        raise RuntimeError("Live API verification failed.")

    summary = {
        "problem_id": "CHEM-10002",
        "crossref_works_queried": len(crossref_hits),
        "crossref_resolved_dois": resolved_dois,
        "crossref_hits": crossref_hits,
        "pubchem_transactinide_audit": {
            "count_z104_to_z118": pubchem_audit["count_z104_to_z118"],
            "missing_ionization_energy": pubchem_audit["missing_ionization_energy"],
            "missing_electronegativity": pubchem_audit["missing_electronegativity"],
            "missing_oxidation_states": pubchem_audit["missing_oxidation_states"],
            "sample_elements": [
                e for e in pubchem_audit["elements"] if e["Z"] in (104, 112, 114, 118)
            ],
        },
        "dirac_sommerfeld_scaling": rel_calc,
    }

    out_path = Path(__file__).with_name("jakeybakeypants-audit-chem-10002-results.json")
    out_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
