#!/usr/bin/env python3
"""Live specification audit script for PHYS-20340 (LA-ODR Infrared Leptonic Resonance Scale Z_IR).

Zero external dependencies (Python 3.12 stdlib only).
Queries:
  1. OpenAlex REST API (W7161563349) & Crossref status for PHYS-20340 provenance audit.
  2. Crossref REST API for Aoyama et al. (2020) Muon g-2 Theory Initiative benchmark.
  3. Deterministic 1-loop vector Z_IR contribution to (g-2)_e, (g-2)_mu & Koide lepton invariant.
"""

from __future__ import annotations

import json
import math
import time
import urllib.error
import urllib.request
from pathlib import Path

ALPHA_EM = 7.2973525643e-3
M_E_MEV = 0.51099895069
M_MU_MEV = 105.6583755
M_TAU_MEV = 1776.86

USER_AGENT = "unsolved-science-spec-audit/1.0 (mailto:audit@unsolvedscience.org)"


def fetch_json_or_status(url: str, timeout: int = 20) -> tuple[int, dict | None]:
    for attempt in range(3):
        req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
        try:
            with urllib.request.urlopen(req, timeout=timeout) as resp:
                return resp.status, json.loads(resp.read().decode("utf-8"))
        except urllib.error.HTTPError as exc:
            if exc.code in (429, 503) and attempt < 2:
                time.sleep(1.5 * (attempt + 1))
                continue
            return exc.code, None
    raise RuntimeError(f"Failed to fetch {url}")


def audit_provenance_and_g2_ref() -> dict:
    _, oa = fetch_json_or_status("https://api.openalex.org/works/https://doi.org/10.13140/rg.2.2.10464.65280")
    cr_target, _ = fetch_json_or_status("https://api.crossref.org/works/10.13140/rg.2.2.10464.65280")
    cr_g2_status, cr_g2 = fetch_json_or_status("https://api.crossref.org/works/10.1016/j.physrep.2020.07.006")
    g2_msg = (cr_g2 or {}).get("message", {})

    return {
        "phys_20340_openalex_id": oa.get("id"),
        "phys_20340_title": oa.get("title"),
        "authors": [a.get("author", {}).get("display_name") for a in oa.get("authorships", [])],
        "is_oa": (oa.get("open_access") or {}).get("is_oa"),
        "oa_url": (oa.get("open_access") or {}).get("oa_url"),
        "has_abstract": bool(oa.get("abstract_inverted_index")),
        "crossref_target_status": cr_target,
        "muon_g2_theory_initiative_ref": {
            "doi": "10.1016/j.physrep.2020.07.006",
            "status": cr_g2_status,
            "title": (g2_msg.get("title") or [""])[0],
            "citations": g2_msg.get("is-referenced-by-count"),
        },
    }


def delta_a_lepton_vector(m_l_mev: float, m_z_ir_mev: float, eps: float) -> float:
    """Exact 1-loop Feynman-parameter integral for dark/IR vector boson Z_IR of mass m_z_ir."""
    n_steps = 4000
    dx = 1.0 / n_steps
    integral = 0.0
    m_l2 = m_l_mev * m_l_mev
    m_z2 = m_z_ir_mev * m_z_ir_mev
    for i in range(n_steps):
        x = (i + 0.5) * dx
        num = 2.0 * m_l2 * x * x * (1.0 - x)
        den = m_l2 * x * x + m_z2 * (1.0 - x)
        integral += (num / den) * dx
    return ((eps * eps * ALPHA_EM) / (2.0 * math.pi)) * integral


def compute_ir_leptonic_constraints() -> dict:
    """Evaluate Koide invariant and (g-2)_e / (g-2)_mu exclusion bounds for candidate M_Z_IR."""
    koide = (M_E_MEV + M_MU_MEV + M_TAU_MEV) / (
        (math.sqrt(M_E_MEV) + math.sqrt(M_MU_MEV) + math.sqrt(M_TAU_MEV)) ** 2
    )
    # Experimental ceilings: |delta a_e| < 1e-12, |delta a_mu| < 3e-9
    eps = 1.0e-3
    scans = []
    for m_ir_mev in (10.0, 100.0, 1000.0, 10000.0):
        da_e = delta_a_lepton_vector(M_E_MEV, m_ir_mev, eps)
        da_mu = delta_a_lepton_vector(M_MU_MEV, m_ir_mev, eps)
        scans.append({
            "M_Z_IR_MeV": m_ir_mev,
            "kinetic_mixing_eps": eps,
            "delta_a_e": float(f"{da_e:.3e}"),
            "delta_a_mu": float(f"{da_mu:.3e}"),
            "exceeds_1e_12_electron_g2": da_e > 1.0e-12,
            "exceeds_3e_9_muon_g2": da_mu > 3.0e-9,
        })
    return {
        "koide_lepton_mass_invariant": round(koide, 7),
        "koide_deviation_from_two_thirds": float(f"{abs(koide - 2.0 / 3.0):.3e}"),
        "z_ir_g2_exclusion_scan": scans,
    }


def main() -> int:
    provenance = audit_provenance_and_g2_ref()
    constraints = compute_ir_leptonic_constraints()

    if provenance["muon_g2_theory_initiative_ref"]["status"] != 200:
        raise RuntimeError("Crossref g-2 reference lookup failed.")

    summary = {
        "problem_id": "PHYS-20340",
        "provenance_audit": provenance,
        "ir_leptonic_resonance_constraints": constraints,
    }
    out_path = Path(__file__).with_name("jakeybakeypants-audit-phys-20340-results.json")
    out_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
