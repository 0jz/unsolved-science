#!/usr/bin/env python3.12
"""Reproducible live API & ISM free-fall efficiency / turbulent-pressure audit for ASTR-10032.

Zero external dependencies (Python 3.12 stdlib only).
Checks:
  1. Local repository verifier existence & catalog shard metadata (ASTR-10032, ASTR-10023, ASTR-10035).
  2. Live Crossref REST API + OpenAlex REST API metadata & citation counts for 5 canonical
     ISM-turbulence, molecular-cloud, and star-formation-rate papers.
  3. Deterministic free-fall timescale t_ff across CNM (50 cm^-3), GMC (100 cm^-3), and dense core
     (10^4 cm^-3) phases, showing the ~150-200x Milky Way star-formation-rate discrepancy without
     turbulent/magnetic/feedback regulation (epsilon_ff ~ 0.005-0.01).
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
OUT_PATH = Path(__file__).resolve().with_name("jakeybakeypants-audit-results-astr-10032.json")

USER_AGENT = "unsolved-science-spec-audit/1.0 (mailto:jakeybakeypants@users.noreply.github.com)"

CANONICAL_DOIS = [
    ("mckee_ostriker_2007_sf_theory", "10.1146/annurev.astro.45.051806.110602"),
    ("zinnecker_yorke_2007_massive_sf", "10.1146/annurev.astro.44.051905.092549"),
    ("lada_2010_sfr_molecular_clouds", "10.1088/0004-637x/724/1/687"),
    ("padoan_nordlund_2011_mhd_sfr", "10.1088/0004-637x/730/1/40"),
    ("hennebelle_falgarone_2012_turbulent_mc", "10.1007/s00159-012-0055-y"),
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


def free_fall_myr(n_cm3: float, mu: float = 2.33) -> float:
    g_cgs = 6.67430e-8
    m_p_g = 1.6726219e-24
    yr_s = 365.25 * 86400.0
    rho = n_cm3 * mu * m_p_g
    t_ff_s = math.sqrt(3.0 * math.pi / (32.0 * g_cgs * rho))
    return t_ff_s / (1e6 * yr_s)


def main() -> None:
    shard_entries = json.loads(SHARD_PATH.read_text(encoding="utf-8"))
    by_id = {e["id"]: e for e in shard_entries if e.get("id") in {"ASTR-10023", "ASTR-10032", "ASTR-10035"}}

    a32 = by_id["ASTR-10032"]
    verifier_rel = a32["verification"]["verifier_repo"]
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

    # Phase free-fall times & Milky Way molecular-gas SFR discrepancy
    t_ff_cnm_myr = free_fall_myr(50.0, mu=1.27)
    t_ff_gmc_myr = free_fall_myr(100.0, mu=2.33)
    t_ff_dense_core_myr = free_fall_myr(1.0e4, mu=2.33)

    mw_mol_gas_msun = 1.0e9
    mw_obs_sfr_msun_yr = 1.8
    unregulated_sfr_msun_yr = mw_mol_gas_msun / (t_ff_gmc_myr * 1e6)
    sfr_overproduction_factor = unregulated_sfr_msun_yr / mw_obs_sfr_msun_yr
    implied_eps_ff = mw_obs_sfr_msun_yr / unregulated_sfr_msun_yr

    # Sonic Mach number M_s = sigma_v / c_s for GMC (sigma_v ~ 2.0 km/s, T = 10 K -> c_s ~ 0.19 km/s)
    k_b = 1.380649e-16
    m_p_g = 1.6726219e-24
    c_s_km_s = math.sqrt(k_b * 10.0 / (2.33 * m_p_g)) / 1e5
    mach_gmc = 2.0 / c_s_km_s

    results = {
        "problem_id": "ASTR-10032",
        "catalog_audit": {
            "title": a32["title"],
            "subfield": a32["subfield"],
            "verification_tier": a32["verification"]["tier"],
            "verification_adapter": a32["verification"]["adapter"],
            "verifier_repo": verifier_rel,
            "verifier_exists": verifier_exists,
            "compound_two_part_question": True,
            "neighboring_entries": {
                "ASTR-10023": by_id["ASTR-10023"]["title"],
                "ASTR-10035": by_id["ASTR-10035"]["title"],
            },
        },
        "crossref_openalex_canonical_papers": crossref_papers,
        "ism_to_gmc_calculations": {
            "cnm_50cm3_t_ff_myr": round(t_ff_cnm_myr, 2),
            "gmc_100cm3_t_ff_myr": round(t_ff_gmc_myr, 2),
            "dense_filament_1e4cm3_t_ff_myr": round(t_ff_dense_core_myr, 3),
            "mw_unregulated_sfr_msun_yr": round(unregulated_sfr_msun_yr, 1),
            "mw_observed_sfr_msun_yr": mw_obs_sfr_msun_yr,
            "unregulated_to_observed_sfr_ratio": round(sfr_overproduction_factor, 1),
            "implied_mean_epsilon_ff": round(implied_eps_ff, 4),
            "gmc_10k_sound_speed_km_s": round(c_s_km_s, 3),
            "gmc_turbulent_mach_at_2kms": round(mach_gmc, 1),
        },
    }

    OUT_PATH.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
