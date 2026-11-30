#!/usr/bin/env python3
"""Live specification audit script for CHEM-10021 (intracellular bioorthogonal click limits).

Zero external dependencies (Python 3.12 stdlib only).
Queries:
  1. Crossref REST API for landmark SPAAC, IEDDA, and bioorthogonal chemistry reviews.
  2. PubChem PUG REST API for canonical reagents & intracellular competitor (glutathione).
  3. Deterministic intracellular half-life, GSH off-target ratio & crowded Smoluchowski ceiling.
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
T_CELL = 310.15  # 37 C mammalian physiological temperature (K)
ETA_WATER_37C = 6.913e-4  # Pa*s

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
        "10.1021/ja044996f",       # Agard, Prescher, Bertozzi 2004 JACS (SPAAC)
        "10.1021/ja8053805",       # Blackman, Royzen, Fox 2008 JACS (Tetrazine-TCO IEDDA)
        "10.1002/anie.200900942",  # Sletten & Bertozzi 2009 Angew. Chem. (Bioorthogonal Chemistry)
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


def audit_pubchem_reagents() -> list[dict]:
    queries = [
        ("glutathione_GSH", "glutathione"),
        ("trans_cyclooctene", "(E)-cyclooctene"),
        ("1_2_4_5_tetrazine", "1,2,4,5-tetrazine"),
        ("benzyl_azide", "benzyl azide"),
    ]
    props = "MolecularFormula,MolecularWeight,TPSA,XLogP"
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
            "xlogp": data.get("XLogP"),
        })
    return out


def compute_intracellular_kinetics_and_crowding() -> dict:
    """Evaluate reaction t_1/2 at 1 uM probe, GSH interference at 5 mM, and Smoluchowski limit."""
    c_probe_m = 1.0e-6    # 1 uM live-cell dosing
    c_gsh_m = 5.0e-3      # 5 mM cytosolic glutathione (5000x probe concentration)

    # Representative literature second-order rate constants (M^-1 s^-1) and GSH side rates
    modalities = [
        ("Staudinger_ligation", 2.0e-3, 1.0e-5),
        ("SPAAC_DBCO_azide", 3.0e-1, 2.0e-4),
        ("SPAAC_BCN_azide", 5.0e-1, 1.0e-4),
        ("IEDDA_tetrazine_TCO_fast", 5.0e4, 1.0e-2),
    ]
    kinetics = []
    for name, k_bio_m_s, k_gsh_m_s in modalities:
        rate_bio = k_bio_m_s * c_probe_m
        t_half_s = math.log(2.0) / rate_bio
        # Pseudo-first-order off-target depletion rate by 5 mM GSH vs target labeling rate at 1 uM
        rate_gsh = k_gsh_m_s * c_gsh_m
        selectivity_ratio = rate_bio / rate_gsh
        gsh_loss_at_thalf_pct = 100.0 * (1.0 - math.exp(-rate_gsh * t_half_s))
        kinetics.append({
            "modality": name,
            "k_bio_M_inv_s_inv": k_bio_m_s,
            "k_GSH_side_M_inv_s_inv": k_gsh_m_s,
            "t_half_at_1uM_s": round(t_half_s, 2),
            "t_half_at_1uM_hours": round(t_half_s / 3600.0, 3),
            "on_target_to_GSH_rate_ratio": round(selectivity_ratio, 3),
            "probe_consumed_by_GSH_in_one_thalf_pct": round(gsh_loss_at_thalf_pct, 2),
        })

    # Smoluchowski diffusion-limited rate k_diff = 8 * R * T / (3 * eta) in L/(mol*s) = 1000 * (8*NA*kB*T / (3*eta))
    # Factor 1000 converts m^3/(mol*s) to M^-1 s^-1
    crowding_viscosity_multipliers = [1.0, 3.0, 10.0]
    smoluchowski = []
    for mult in crowding_viscosity_multipliers:
        eta = ETA_WATER_37C * mult
        k_diff_m_s = 1000.0 * (8.0 * NA * KB * T_CELL) / (3.0 * eta)
        smoluchowski.append({
            "relative_cytoplasm_viscosity": mult,
            "k_diffusion_ceiling_M_inv_s_inv": float(f"{k_diff_m_s:.3e}"),
        })

    return {
        "probe_conc_uM": 1.0,
        "cytosolic_GSH_mM": 5.0,
        "modalities": kinetics,
        "crowded_smoluchowski_limits_37C": smoluchowski,
    }


def main() -> int:
    crossref_hits = audit_crossref()
    pubchem_reagents = audit_pubchem_reagents()
    kinetics_audit = compute_intracellular_kinetics_and_crowding()

    resolved = sum(1 for x in crossref_hits if x["status"] == "resolved")
    if resolved < 3 or len(pubchem_reagents) != 4:
        raise RuntimeError("Live API verification failed.")

    summary = {
        "problem_id": "CHEM-10021",
        "crossref_resolved_dois": resolved,
        "crossref_hits": crossref_hits,
        "pubchem_reagents": pubchem_reagents,
        "intracellular_kinetics_audit": kinetics_audit,
    }
    out_path = Path(__file__).with_name("jakeybakeypants-audit-chem-10021-results.json")
    out_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
