#!/usr/bin/env python3.12
"""Reproducible live API & Eddington-limit / metallicity-wind audit for ASTR-10031.

Zero external dependencies (Python 3.12 stdlib only).
Checks:
  1. Local repository verifier existence & catalog shard metadata (ASTR-10031, ASTR-10023, ASTR-10030).
  2. Live Crossref REST API + OpenAlex REST API metadata & citation counts for 5 canonical
     very-massive-star (R136a1), super-Eddington, and Population III papers.
  3. Deterministic electron-scattering Eddington luminosity L_Edd(M, X), Eddington factor Gamma_e
     for R136a1 (150-250 M_sun), LMC vs Milky Way line-driven wind scaling (Z^0.85), and
     unresolved-binary mass inflation bias.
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
OUT_PATH = Path(__file__).resolve().with_name("jakeybakeypants-audit-results-astr-10031.json")

USER_AGENT = "unsolved-science-spec-audit/1.0 (mailto:jakeybakeypants@users.noreply.github.com)"

CANONICAL_DOIS = [
    ("schaerer_2002_pop3", "10.1051/0004-6361:20011619"),
    ("crowther_2010_r136a1", "10.1111/j.1365-2966.2010.17167.x"),
    ("brands_2022_r136_hst", "10.1051/0004-6361/202142742"),
    ("super_eddington_2022", "10.1051/0004-6361/202244044"),
    ("klessen_glover_2023_first_stars", "10.1146/annurev-astro-071221-053453"),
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


def eddington_luminosity_lsun(mass_msun: float, x_h: float = 0.70) -> float:
    g_cgs = 6.67430e-8
    m_sun_g = 1.98847e33
    c_cgs = 2.99792458e10
    l_sun_erg_s = 3.828e33
    kappa_e = 0.20 * (1.0 + x_h)
    l_edd_erg_s = 4.0 * math.pi * g_cgs * (mass_msun * m_sun_g) * c_cgs / kappa_e
    return l_edd_erg_s / l_sun_erg_s


def main() -> None:
    shard_entries = json.loads(SHARD_PATH.read_text(encoding="utf-8"))
    by_id = {e["id"]: e for e in shard_entries if e.get("id") in {"ASTR-10023", "ASTR-10030", "ASTR-10031"}}

    a31 = by_id["ASTR-10031"]
    verifier_rel = a31["verification"]["verifier_repo"]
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

    # Eddington luminosity calculations across canonical extreme-mass regimes
    l_edd_150 = eddington_luminosity_lsun(150.0, 0.70)
    l_edd_250 = eddington_luminosity_lsun(250.0, 0.70)
    l_edd_300_pop3 = eddington_luminosity_lsun(300.0, 0.76)

    # R136a1 benchmark luminosity log(L/L_sun) ~ 6.79 -> L ~ 6.17e6 L_sun
    l_r136a1_obs_lsun = 10.0 ** 6.79
    gamma_e_at_250 = l_r136a1_obs_lsun / l_edd_250
    gamma_e_at_200 = l_r136a1_obs_lsun / eddington_luminosity_lsun(200.0, 0.70)

    # Vink et al. metallicity-dependent O/VMS wind scaling: M_dot ~ Z^0.85
    lmc_z_rel = 0.40
    emp_z_rel = 1.0e-4  # EMP [Fe/H] = -4
    wind_lmc_to_mw = lmc_z_rel ** 0.85
    wind_emp_to_mw = emp_z_rel ** 0.85

    # Mass-luminosity flattening in Eddington-dominated regime (L ~ M^1.3 -> equal-mass binary 2x L boosts apparent single M by 2^(1/1.3))
    binary_apparent_single_mass_boost = 2.0 ** (1.0 / 1.3)

    results = {
        "problem_id": "ASTR-10031",
        "catalog_audit": {
            "title": a31["title"],
            "subfield": a31["subfield"],
            "verification_tier": a31["verification"]["tier"],
            "verification_adapter": a31["verification"]["adapter"],
            "verifier_repo": verifier_rel,
            "verifier_exists": verifier_exists,
            "unbounded_extreme_axis": True,
            "overlapping_entries": {
                "ASTR-10023": by_id["ASTR-10023"]["title"],
                "ASTR-10030": by_id["ASTR-10030"]["title"],
            },
        },
        "crossref_openalex_canonical_papers": crossref_papers,
        "extreme_star_calculations": {
            "l_edd_150msun_x070_lsun": float(f"{l_edd_150:.3e}"),
            "l_edd_250msun_x070_lsun": float(f"{l_edd_250:.3e}"),
            "l_edd_300msun_pop3_x076_lsun": float(f"{l_edd_300_pop3:.3e}"),
            "r136a1_obs_lsun_at_log6_79": float(f"{l_r136a1_obs_lsun:.3e}"),
            "r136a1_gamma_e_at_250msun": round(gamma_e_at_250, 3),
            "r136a1_gamma_e_at_200msun": round(gamma_e_at_200, 3),
            "wind_ratio_lmc_0_4zsun_vs_mw": round(wind_lmc_to_mw, 3),
            "wind_ratio_emp_1e_4zsun_vs_mw": float(f"{wind_emp_to_mw:.3e}"),
            "unresolved_equal_binary_mass_inflation_factor": round(binary_apparent_single_mass_boost, 2),
        },
    }

    OUT_PATH.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
