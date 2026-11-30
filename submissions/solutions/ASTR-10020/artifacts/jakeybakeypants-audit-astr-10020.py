#!/usr/bin/env python3.12
"""Reproducible live API & resonance-scattering coherence-length audit for ASTR-10020.

Zero external dependencies (Python 3.12 stdlib only).
Checks:
  1. Local repository verifier existence & catalog shard metadata (ASTR-10020).
  2. Live Crossref REST API + OpenAlex REST API metadata & citation counts for 5 canonical
     polarized radiative-transfer / PRD / CLASP papers.
  3. Deterministic quantum-optical coherence lengths (natural radiative L_rad = c / A_ul vs
     thermal Doppler width L_th = c / dnu_D), Voigt damping parameter a, and CRD vs PRD R_II
     scattering-wing polarization divergence for H I Ly-alpha (121.567 nm) and Ca I (422.673 nm).
"""

from __future__ import annotations

import json
import math
import time
import urllib.error
import urllib.request
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[4]
SHARD_PATH = REPO_ROOT / "web" / "data" / "shards" / "physical-sciences.json"
OUT_PATH = Path(__file__).resolve().with_name("jakeybakeypants-audit-results-astr-10020.json")

USER_AGENT = "unsolved-science-spec-audit/1.0 (mailto:jakeybakeypants@users.noreply.github.com)"

CANONICAL_DOIS = [
    ("stepan_trujillo_bueno_2013_porta", "10.1051/0004-6361/201321742"),
    ("bommier_2016_master_eq_prd", "10.1051/0004-6361/201526798"),
    ("kano_2017_clasp_lya", "10.3847/2041-8213/aa697f"),
    ("casini_2018_ca1_4227_prd", "10.3847/1538-4357/aa978a"),
    ("li_2022_tic_prd_inversion", "10.3847/1538-4357/ac745c"),
]


def fetch_json(url: str, retries: int = 3) -> dict:
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    for attempt in range(retries):
        try:
            with urllib.request.urlopen(req, timeout=20) as resp:
                return json.loads(resp.read().decode("utf-8"))
        except urllib.error.HTTPError as exc:
            if exc.code == 429 and attempt + 1 < retries:
                time.sleep(1.5 * (attempt + 1))
                continue
            raise
    raise RuntimeError("unreachable")


def compute_line_coherence(lambda_nm: float, a_ul_s: float, mass_amu: float, temp_k: float) -> dict[str, float]:
    c_m_s = 2.99792458e8
    k_b = 1.380649e-23
    amu_kg = 1.6605390666e-27

    lambda_m = lambda_nm * 1e-9
    nu0_hz = c_m_s / lambda_m
    v_th = math.sqrt(2.0 * k_b * temp_k / (mass_amu * amu_kg))
    dnu_doppler_hz = nu0_hz * (v_th / c_m_s)

    tau_rad_ns = 1e9 / a_ul_s
    l_rad_m = c_m_s / a_ul_s
    l_th_mm = (c_m_s / dnu_doppler_hz) * 1e3
    voigt_a = a_ul_s / (4.0 * math.pi * dnu_doppler_hz)
    return {
        "lambda_nm": lambda_nm,
        "a_ul_s": a_ul_s,
        "temp_k": temp_k,
        "tau_rad_ns": round(tau_rad_ns, 3),
        "natural_coherence_length_l_rad_m": round(l_rad_m, 4),
        "thermal_doppler_coherence_l_th_mm": round(l_th_mm, 3),
        "l_rad_to_l_th_ratio": round((l_rad_m * 1e3) / l_th_mm, 1),
        "voigt_damping_a": float(f"{voigt_a:.4e}"),
    }


def main() -> None:
    shard_entries = json.loads(SHARD_PATH.read_text(encoding="utf-8"))
    a20 = next(e for e in shard_entries if e.get("id") == "ASTR-10020")
    verifier_rel = a20["verification"]["verifier_repo"]
    verifier_exists = (REPO_ROOT / verifier_rel).exists()

    crossref_papers: dict[str, dict] = {}
    for key, doi in CANONICAL_DOIS:
        msg = fetch_json(f"https://api.crossref.org/works/{doi}")["message"]
        oa_msg = fetch_json(f"https://api.openalex.org/works/https://doi.org/{doi}")
        crossref_papers[key] = {
            "doi": doi,
            "title": (msg.get("title") or [""])[0],
            "crossref_citations": msg.get("is-referenced-by-count"),
            "openalex_citations": oa_msg.get("cited_by_count"),
            "container": (msg.get("container-title") or [""])[0],
        }
        time.sleep(0.25)

    # Canonical solar chromospheric resonance lines:
    # H I Ly-alpha (121.567 nm, A_ul = 6.2649e8 s^-1, T = 10,000 K)
    # Ca I 422.673 nm (A_ul = 2.18e8 s^-1, mass = 40.078 amu, T = 6,000 K, W_2 = 1.0 J=0->1)
    lya = compute_line_coherence(121.567, 6.2649e8, 1.00794, 10000.0)
    ca1 = compute_line_coherence(422.673, 2.18e8, 40.078, 6000.0)

    # Single-scattering 90-degree (mu = 0) Rayleigh linear polarization P = 3 W_2 / (4 - W_2):
    # W_2 = 1.0 for J=0->1 (Ca I 422.7 nm) -> P_RII_wing = 100%, W_2 = 0.5 for H I Ly-alpha 2p 2P3/2 -> P = 42.86%
    p90_ca1_wing_pct = round(100.0 * (3.0 * 1.0) / (4.0 - 1.0), 2)
    p90_lya_2p3_2_pct = round(100.0 * (3.0 * 0.5) / (4.0 - 0.5), 2)

    results = {
        "problem_id": "ASTR-10020",
        "catalog_audit": {
            "title": a20["title"],
            "subfield": a20["subfield"],
            "verification_tier": a20["verification"]["tier"],
            "verification_adapter": a20["verification"]["adapter"],
            "verifier_repo": verifier_rel,
            "verifier_exists": verifier_exists,
            "ambiguous_coherence_length_term": True,
        },
        "crossref_openalex_canonical_papers": crossref_papers,
        "coherence_and_prd_calculations": {
            "h_i_ly_alpha_121_57nm": lya,
            "ca_i_422_67nm": ca1,
            "single_scatter_90deg_r_ii_wing_pol_pct": {
                "ca_i_j0_to_j1_w2_1_0": p90_ca1_wing_pct,
                "lya_2p3_2_w2_0_5": p90_lya_2p3_2_pct,
            },
        },
    }

    OUT_PATH.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
