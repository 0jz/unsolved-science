#!/usr/bin/env python3.12
"""Reproducible live API & galactic baryon/metal-cycle degeneracy audit for ASTR-10035.

Zero external dependencies (Python 3.12 stdlib only).
Checks:
  1. Local repository verifier existence & catalog shard metadata (ASTR-10035, ASTR-10032, ASTR-10040).
  2. Live Crossref REST API + OpenAlex REST API metadata & citation counts for 5 canonical
     CGM, galactic-wind, metal-budget, and mass-metallicity-relation papers.
  3. Deterministic Planck cosmic baryon budget in a 10^12 M_sun L* halo (missing ~61.6% disk baryons),
     Peeples et al. (2014) metal-production budget, and bathtub-regulator mass-loading eta_m degeneracy
     across closed-box (3.11 Z_sun), L* (eta_m = 1.3), and dwarf (eta_m = 18.1) galaxies.
"""

from __future__ import annotations

import json
import time
import urllib.error
import urllib.request
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[4]
SHARD_PATH = REPO_ROOT / "web" / "data" / "shards" / "physical-sciences.json"
OUT_PATH = Path(__file__).resolve().with_name("jakeybakeypants-audit-results-astr-10035.json")

USER_AGENT = "unsolved-science-spec-audit/1.0 (mailto:jakeybakeypants@users.noreply.github.com)"

CANONICAL_DOIS = [
    ("tremonti_2004_mzr", "10.1086/423264"),
    ("veilleux_2005_galactic_winds", "10.1146/annurev.astro.43.072103.150610"),
    ("peeples_2014_metal_budget", "10.1088/0004-637x/786/1/54"),
    ("king_pounds_2015_agn_outflows", "10.1146/annurev-astro-082214-122316"),
    ("tumlinson_2017_cgm", "10.1146/annurev-astro-091916-055240"),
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
    by_id = {e["id"]: e for e in shard_entries if e.get("id") in {"ASTR-10032", "ASTR-10035", "ASTR-10040"}}

    a35 = by_id["ASTR-10035"]
    verifier_rel = a35["verification"]["verifier_repo"]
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

    # Planck 2018 cosmic baryon fraction f_b = Omega_b / Omega_m = 0.0493 / 0.3153
    f_b = 0.0493 / 0.3153
    m_halo_msun = 1.0e12
    m_baryon_budget_msun = f_b * m_halo_msun
    m_star_mw_msun = 5.0e10
    m_ism_mw_msun = 1.0e10
    m_disk_baryons_msun = m_star_mw_msun + m_ism_mw_msun
    disk_baryon_fraction_pct = 100.0 * m_disk_baryons_msun / m_baryon_budget_msun
    missing_halo_baryons_msun = m_baryon_budget_msun - m_disk_baryons_msun

    # Bathtub / leaky-box metal regulator: Z_eq = y_Z / (1 - R + eta_m)
    # Using y_Z = 0.025 (yield per formed star mass), return fraction R = 0.40, Z_sun = 0.0134
    y_z = 0.025
    r_ret = 0.40
    z_sun = 0.0134

    def z_in_zsun(eta_m: float) -> float:
        return (y_z / (1.0 - r_ret + eta_m)) / z_sun

    # Solve eta_m required for 1.0 Z_sun and 0.1 Z_sun dwarf galaxy
    eta_for_1zsun = y_z / (1.0 * z_sun) - (1.0 - r_ret)
    eta_for_0_1zsun = y_z / (0.1 * z_sun) - (1.0 - r_ret)

    # Total metals produced in forming 5e10 M_sun surviving stars (M_formed = M_star / (1 - R))
    m_formed_msun = m_star_mw_msun / (1.0 - r_ret)
    total_metals_produced_msun = y_z * m_formed_msun
    ism_metals_at_1zsun_msun = m_ism_mw_msun * z_sun
    # Stars at ~0.7 Z_sun mean metallicity retain ~ 0.7 * Z_sun * M_star
    stellar_metals_msun = m_star_mw_msun * 0.7 * z_sun
    disk_metal_retention_pct = 100.0 * (ism_metals_at_1zsun_msun + stellar_metals_msun) / total_metals_produced_msun

    results = {
        "problem_id": "ASTR-10035",
        "catalog_audit": {
            "title": a35["title"],
            "subfield": a35["subfield"],
            "verification_tier": a35["verification"]["tier"],
            "verification_adapter": a35["verification"]["adapter"],
            "verifier_repo": verifier_rel,
            "verifier_exists": verifier_exists,
            "neighboring_entries": {
                "ASTR-10032": by_id["ASTR-10032"]["title"],
                "ASTR-10040": by_id["ASTR-10040"]["title"],
            },
        },
        "crossref_openalex_canonical_papers": crossref_papers,
        "baryon_and_metal_budget_calculations": {
            "cosmic_f_b": round(f_b, 4),
            "lstar_1e12_baryon_budget_msun": float(f"{m_baryon_budget_msun:.3e}"),
            "mw_disk_baryons_msun": float(f"{m_disk_baryons_msun:.3e}"),
            "disk_baryon_retention_pct": round(disk_baryon_fraction_pct, 1),
            "cgm_or_ejected_baryons_msun": float(f"{missing_halo_baryons_msun:.3e}"),
            "closed_box_eta0_z_in_zsun": round(z_in_zsun(0.0), 2),
            "eta_m_for_1_0zsun_lstar": round(eta_for_1zsun, 2),
            "eta_m_for_0_1zsun_dwarf": round(eta_for_0_1zsun, 2),
            "total_metals_produced_msun": float(f"{total_metals_produced_msun:.3e}"),
            "disk_stars_plus_ism_metal_retention_pct": round(disk_metal_retention_pct, 1),
        },
    }

    OUT_PATH.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
