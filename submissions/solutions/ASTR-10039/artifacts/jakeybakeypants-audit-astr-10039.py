#!/usr/bin/env python3.12
"""Reproducible live API & LRD stellar-density / AGN-Eddington tension audit for ASTR-10039.

Zero external dependencies (Python 3.12 stdlib only).
Checks:
  1. Local repository verifier existence & catalog shard metadata (ASTR-10039, ASTR-10045).
  2. Live Crossref REST API metadata & citation counts for 5 canonical JWST Little Red Dots papers.
  3. Deterministic surface-density calculation (10^11 M_sun inside r_e = 150 pc -> 7.07e5 M_sun/pc^2,
     7.1x above the ~1e5 M_sun/pc^2 maximum stellar feedback ceiling), halo-baryon mass requirement,
     and AGN Eddington luminosity (1.26e45 erg/s at 10^7 M_sun) vs X-ray/MIRI weakness constraints.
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
OUT_PATH = Path(__file__).resolve().with_name("jakeybakeypants-audit-results-astr-10039.json")

USER_AGENT = "unsolved-science-spec-audit/1.0 (mailto:jakeybakeypants@users.noreply.github.com)"

CANONICAL_DOIS = [
    ("matthee_2024_lrd_agn", "10.3847/1538-4357/ad2345"),
    ("greene_2024_uncover_lrd", "10.3847/1538-4357/ad1e5f"),
    ("kokorev_2024_lrd_census", "10.3847/1538-4357/ad4265"),
    ("perez_gonzalez_2024_miri_smiles", "10.3847/1538-4357/ad38bb"),
    ("kocevski_2025_lrd_rise", "10.3847/1538-4357/adbc7d"),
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
    by_id = {e["id"]: e for e in shard_entries if e.get("id") in {"ASTR-10039", "ASTR-10045"}}

    a39 = by_id["ASTR-10039"]
    verifier_rel = a39["verification"]["verifier_repo"]
    verifier_exists = (REPO_ROOT / verifier_rel).exists()

    crossref_papers: dict[str, dict] = {}
    for key, doi in CANONICAL_DOIS:
        msg = fetch_json(f"https://api.crossref.org/works/{doi}")["message"]
        crossref_papers[key] = {
            "doi": doi,
            "title": (msg.get("title") or [""])[0],
            "crossref_citations": msg.get("is-referenced-by-count"),
            "container": (msg.get("container-title") or [""])[0],
        }
        time.sleep(0.25)

    # Pure-stellar LRD surface density & halo tension (M_* = 10^11 M_sun inside r_e = 150 pc)
    m_star_pure_stellar = 1.0e11
    r_e_pc = 150.0
    sigma_star_msun_pc2 = m_star_pure_stellar / (2.0 * math.pi * (r_e_pc ** 2))
    hopkins_max_sigma_msun_pc2 = 1.0e5
    sigma_excess_ratio = sigma_star_msun_pc2 / hopkins_max_sigma_msun_pc2

    # Required halo mass at f_b = 0.1564 for eps_* = 1.0 (impossible upper limit) vs eps_* = 0.20
    f_b = 0.0493 / 0.3153
    m_halo_eps100_msun = m_star_pure_stellar / f_b
    m_halo_eps20_msun = m_star_pure_stellar / (0.20 * f_b)

    # AGN alternative: M_BH = 10^7 M_sun -> L_Edd = 1.26e38 * M_BH (erg/s)
    m_bh_msun = 1.0e7
    l_edd_1e7_erg_s = 1.257e38 * m_bh_msun
    # Standard Marconi/Lusso AGN bolometric-to-X-ray ratio k_X ~ 20 vs observed Chandra L_X suppression (>30x weaker)
    expected_lx_erg_s = l_edd_1e7_erg_s / 20.0

    results = {
        "problem_id": "ASTR-10039",
        "catalog_audit": {
            "title": a39["title"],
            "subfield": a39["subfield"],
            "verification_tier": a39["verification"]["tier"],
            "verification_adapter": a39["verification"]["adapter"],
            "verifier_repo": verifier_rel,
            "verifier_exists": verifier_exists,
            "coupled_entry_astr_10045": by_id["ASTR-10045"]["title"],
        },
        "crossref_canonical_papers": crossref_papers,
        "lrd_tension_calculations": {
            "pure_stellar_1e11_r150pc_sigma_msun_pc2": round(sigma_star_msun_pc2, 1),
            "hopkins_2010_feedback_ceiling_msun_pc2": hopkins_max_sigma_msun_pc2,
            "stellar_sigma_to_ceiling_ratio": round(sigma_excess_ratio, 2),
            "min_halo_mass_eps1_0_msun": float(f"{m_halo_eps100_msun:.3e}"),
            "realistic_halo_mass_eps0_2_msun": float(f"{m_halo_eps20_msun:.3e}"),
            "agn_1e7msun_l_edd_erg_s": float(f"{l_edd_1e7_erg_s:.3e}"),
            "standard_agn_expected_lx_erg_s": float(f"{expected_lx_erg_s:.3e}"),
        },
    }

    OUT_PATH.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
