#!/usr/bin/env python3.12
"""Reproducible live API & UHECR GZK-horizon / Hillas-confinement audit for ASTR-10027.

Zero external dependencies (Python 3.12 stdlib only).
Checks:
  1. Local repository verifier existence & catalog shard metadata (ASTR-10027).
  2. Live Crossref REST API + OpenAlex REST API metadata & citation counts for 5 canonical
     UHECR / GZK / Oh-My-God / Auger / Amaterasu papers.
  3. Deterministic GZK photopion threshold, CMB photon-density energy-loss length, Oh-My-God (3.2e20 eV)
     and Amaterasu (2.44e20 eV) Lorentz factors, and Z=1 proton vs Z=26 Fe Hillas magnetic-rigidity
     and extragalactic deflection ratios.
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
OUT_PATH = Path(__file__).resolve().with_name("jakeybakeypants-audit-results-astr-10027.json")

USER_AGENT = "unsolved-science-spec-audit/1.0 (mailto:jakeybakeypants@users.noreply.github.com)"

CANONICAL_DOIS = [
    ("greisen_1966_gzk", "10.1103/PhysRevLett.16.748"),
    ("bird_1995_oh_my_god", "10.1086/175344"),
    ("kotera_olinto_2011_uhecr", "10.1146/annurev-astro-081710-102620"),
    ("auger_2017_dipole", "10.1126/science.aan4338"),
    ("ta_2023_amaterasu", "10.1126/science.abo5095"),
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


def main() -> None:
    shard_entries = json.loads(SHARD_PATH.read_text(encoding="utf-8"))
    a27 = next(e for e in shard_entries if e.get("id") == "ASTR-10027")
    verifier_rel = a27["verification"]["verifier_repo"]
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

    # Deterministic GZK photopion threshold & UHECR rigidity calculations
    m_p_ev = 9.38272e8
    m_pi_ev = 1.39570e8
    k_b_ev_k = 8.617333e-5
    t_cmb_k = 2.7255
    mean_cmb_ev = 2.701 * k_b_ev_k * t_cmb_k  # ~6.34e-4 eV
    wien_2x_cmb_ev = 2.0 * mean_cmb_ev  # representative ~1.27e-3 eV Wien-tail target

    # Head-on photopion threshold: E_th = m_pi * (2 m_p + m_pi) / (4 * eps_gamma)
    e_gzk_mean_cmb_ev = m_pi_ev * (2.0 * m_p_ev + m_pi_ev) / (4.0 * mean_cmb_ev)
    e_gzk_wien_2x_ev = m_pi_ev * (2.0 * m_p_ev + m_pi_ev) / (4.0 * wien_2x_cmb_ev)

    # CMB photon number density n_cmb ~ 410.7 cm^-3, Delta-resonance cross section ~ 5e-28 cm^2,
    # inelasticity K_pi ~ 0.2 -> energy-loss attenuation length lambda_loss = 1 / (n * sigma * K_pi)
    n_cmb_cm3 = 410.7
    sigma_delta_cm2 = 5.0e-28
    k_inel = 0.20
    mpc_cm = 3.08567758e24
    lambda_int_mpc = (1.0 / (n_cmb_cm3 * sigma_delta_cm2)) / mpc_cm
    lambda_loss_mpc = lambda_int_mpc / k_inel

    # Oh-My-God (3.2e20 eV) & Amaterasu (2.44e20 eV)
    e_omg_ev = 3.2e20
    e_amaterasu_ev = 2.44e20
    gamma_omg = e_omg_ev / m_p_ev
    gamma_amaterasu = e_amaterasu_ev / m_p_ev

    # Hillas magnetic rigidity R = E / (Z * e * c) in V (or T*m = E_eV / (Z * c))
    c_m_s = 2.99792458e8
    br_proton_t_m = e_omg_ev / c_m_s
    br_iron_z26_t_m = br_proton_t_m / 26.0

    # 10-15% Auger/TA energy-scale shift impact on E^-4.2 GZK-tail integral flux: (1.15)^3.2
    flux_shift_15pct_energy_scale = 1.15 ** 3.2

    results = {
        "problem_id": "ASTR-10027",
        "catalog_audit": {
            "title": a27["title"],
            "subfield": a27["subfield"],
            "verification_tier": a27["verification"]["tier"],
            "verification_adapter": a27["verification"]["adapter"],
            "verifier_repo": verifier_rel,
            "verifier_exists": verifier_exists,
        },
        "crossref_openalex_canonical_papers": crossref_papers,
        "uhecr_gzk_calculations": {
            "mean_cmb_photon_ev": float(f"{mean_cmb_ev:.4e}"),
            "gzk_headon_threshold_mean_cmb_ev": float(f"{e_gzk_mean_cmb_ev:.3e}"),
            "gzk_headon_threshold_wien2x_ev": float(f"{e_gzk_wien_2x_ev:.3e}"),
            "delta_resonance_mfp_mpc": round(lambda_int_mpc, 2),
            "proton_gzk_energy_loss_length_mpc": round(lambda_loss_mpc, 2),
            "omg_3_2e20_proton_lorentz_gamma": float(f"{gamma_omg:.3e}"),
            "amaterasu_2_44e20_proton_lorentz_gamma": float(f"{gamma_amaterasu:.3e}"),
            "omg_hillas_br_proton_z1_t_m": float(f"{br_proton_t_m:.3e}"),
            "omg_hillas_br_iron_z26_t_m": float(f"{br_iron_z26_t_m:.3e}"),
            "flux_shift_from_15pct_energy_scale_offset": round(flux_shift_15pct_energy_scale, 2),
        },
    }

    OUT_PATH.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
