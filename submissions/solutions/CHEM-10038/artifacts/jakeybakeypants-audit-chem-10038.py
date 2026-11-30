#!/usr/bin/env python3
"""Live specification audit script for CHEM-10038 (faster-than-diffusion enzyme kinetics).

Zero external dependencies (Python 3.12 stdlib only).
Queries:
  1. Crossref REST API for landmark SOD1, AChE electrostatic steering, and catalytic proficiency papers.
  2. PubChem PUG REST API for canonical fast-enzyme substrates (acetylcholine, superoxide, CO2, H2O2).
  3. Deterministic Debye-Smoluchowski electrostatic steering & patch-radius ceiling calculation.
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
        "10.1038/358347a0",        # Getzoff et al. 1992 Nature (SOD1 electrostatic guidance)
        "10.1073/pnas.90.11.5128", # Ripoll et al. 1993 PNAS (AChE aromatic gorge electrostatics)
        "10.1126/science.7809611", # Radzicka & Wolfenden 1995 Science (A proficient enzyme)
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


def audit_pubchem_substrates() -> list[dict]:
    cids = [
        ("acetylcholine_cation", 187),
        ("superoxide_anion", 5359597),
        ("CO2", 280),
        ("H2O2", 784),
    ]
    props = "MolecularFormula,MolecularWeight,Charge"
    out = []
    for label, cid in cids:
        url = f"https://pubchem.ncbi.nlm.nih.gov/rest/pug/compound/cid/{cid}/property/{props}/JSON"
        data = fetch_json(url)["PropertyTable"]["Properties"][0]
        out.append({
            "label": label,
            "cid": data["CID"],
            "formula": data["MolecularFormula"],
            "molecular_weight_Da": float(data["MolecularWeight"]),
            "charge": data.get("Charge"),
        })
    return out


def compute_debye_smoluchowski_steering() -> dict:
    """Compare naive uncharged patch limit vs screened Debye-Smoluchowski electrostatic steering."""
    d_sub = 5.0e-10   # m^2/s small substrate diffusion coefficient in water (298 K)
    d_enz = 6.0e-11   # m^2/s enzyme diffusion coefficient
    d_rel = d_sub + d_enz
    l_bjerrum_m = 0.7149e-9  # water at 298.15 K

    # Naive geometric active-site patch (R_patch = 0.20 nm, neutral)
    r_patch_m = 0.20e-9
    k_patch_naive = 4.0 * math.pi * d_rel * r_patch_m * NA * 1e3  # M^-1 s^-1 (1 m^3 = 1000 L)

    # Effective capture radius with electrostatic funnel (R_eff = 1.5 nm, z_E*z_S = -4)
    r_eff_m = 1.5e-9
    z_prod = -4.0  # attractive opposite charges
    ionic_strengths_m = [0.001, 0.01, 0.15, 0.50]

    # Debye length lambda_D (nm) = 0.304 / sqrt(I) in water at 298 K
    rows = []
    for i_m in ionic_strengths_m:
        lambda_d_m = (0.30401e-9) / math.sqrt(i_m)
        # Screened Coulomb contact parameter chi_eff = |z1*z2| * l_B / R_eff * exp(-R_eff / lambda_D)
        chi = (-z_prod * l_bjerrum_m / r_eff_m) * math.exp(-r_eff_m / lambda_d_m)
        f_elec = chi / (1.0 - math.exp(-chi)) if chi > 1e-9 else 1.0
        k_steered = 4.0 * math.pi * d_rel * r_eff_m * NA * 1e3 * f_elec
        rows.append({
            "ionic_strength_M": i_m,
            "debye_length_nm": round(lambda_d_m * 1e9, 3),
            "electrostatic_factor_f_elec": round(f_elec, 3),
            "k_Debye_Smoluchowski_M_inv_s_inv": float(f"{k_steered:.3e}"),
            "ratio_over_naive_0.2nm_patch": round(k_steered / k_patch_naive, 2),
        })

    return {
        "naive_neutral_0.2nm_patch_limit_M_inv_s_inv": float(f"{k_patch_naive:.3e}"),
        "steered_R_1.5nm_z_prod_minus4": rows,
    }


def main() -> int:
    crossref_hits = audit_crossref()
    substrates = audit_pubchem_substrates()
    steering = compute_debye_smoluchowski_steering()

    resolved = sum(1 for x in crossref_hits if x["status"] == "resolved")
    if resolved < 3 or len(substrates) != 4:
        raise RuntimeError("Live API verification failed.")

    summary = {
        "problem_id": "CHEM-10038",
        "crossref_resolved_dois": resolved,
        "crossref_hits": crossref_hits,
        "pubchem_substrates": substrates,
        "debye_smoluchowski_steering_audit": steering,
    }
    out_path = Path(__file__).with_name("jakeybakeypants-audit-chem-10038-results.json")
    out_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
