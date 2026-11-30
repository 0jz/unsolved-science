#!/usr/bin/env python3.12
"""Reproducible live API & survey-completeness bias audit for ASTR-10008.

Zero external dependencies (Python 3.12 stdlib only).
Checks:
  1. Local repository verifier existence & catalog shard metadata (ASTR-10008, ASTR-10009).
  2. Live NASA Exoplanet Archive TAP API (pscomppars) counts of total, transit, RV, microlensing,
     Hot Jupiters, cold Jupiters, and strict Jupiter analogs (plus G-dwarf subset).
  3. Live Crossref REST API metadata & citation counts for 4 canonical occurrence-rate / Grand Tack papers.
  4. Deterministic geometric transit probability, 3-transit baseline duration, and RV semi-amplitude
     for a true Jupiter analog (a = 5.204 AU, M = 1 M_J) vs a Hot Jupiter (a = 0.05 AU, M = 1 M_J).
"""

from __future__ import annotations

import json
import math
import time
import urllib.error
import urllib.parse
import urllib.request
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[4]
SHARD_PATH = REPO_ROOT / "web" / "data" / "shards" / "physical-sciences.json"
OUT_PATH = Path(__file__).resolve().with_name("jakeybakeypants-audit-results-astr-10008.json")

USER_AGENT = "unsolved-science-spec-audit/1.0 (mailto:jakeybakeypants@users.noreply.github.com)"

CANONICAL_DOIS = [
    ("cumming_2008_keck_occurrence", "10.1086/588487"),
    ("wittenmyer_2020_cool_jupiters", "10.1093/mnras/stz3436"),
    ("fulton_2017_cks_radius_gap", "10.3847/1538-3881/aa80eb"),
    ("obrien_2014_grand_tack", "10.1016/j.icarus.2014.05.009"),
]


def fetch_json(url: str, retries: int = 3) -> dict | list:
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    for attempt in range(retries):
        try:
            with urllib.request.urlopen(req, timeout=25) as resp:
                return json.loads(resp.read().decode("utf-8"))
        except urllib.error.HTTPError as exc:
            if exc.code == 429 and attempt + 1 < retries:
                time.sleep(1.5 * (attempt + 1))
                continue
            raise


def main() -> None:
    shard_entries = json.loads(SHARD_PATH.read_text(encoding="utf-8"))
    by_id = {e["id"]: e for e in shard_entries if e.get("id") in {"ASTR-10008", "ASTR-10009"}}

    a8 = by_id["ASTR-10008"]
    verifier_rel = a8["verification"]["verifier_repo"]
    verifier_exists = (REPO_ROOT / verifier_rel).exists()

    # Live NASA Exoplanet Archive TAP API (confirmed planets: pscomppars)
    sql = (
        "SELECT "
        "COUNT(*) AS total_planets, "
        "SUM(CASE WHEN discoverymethod = 'Transit' THEN 1 ELSE 0 END) AS transit_n, "
        "SUM(CASE WHEN discoverymethod = 'Radial Velocity' THEN 1 ELSE 0 END) AS rv_n, "
        "SUM(CASE WHEN discoverymethod = 'Microlensing' THEN 1 ELSE 0 END) AS microlensing_n, "
        "SUM(CASE WHEN pl_orbper < 10 AND pl_bmassj >= 0.3 THEN 1 ELSE 0 END) AS hot_jupiters, "
        "SUM(CASE WHEN pl_orbsmax BETWEEN 3.0 AND 10.0 AND pl_bmassj BETWEEN 0.3 AND 3.0 THEN 1 ELSE 0 END) AS cold_jupiter_analogs, "
        "SUM(CASE WHEN pl_orbsmax BETWEEN 4.0 AND 6.5 AND pl_bmassj BETWEEN 0.5 AND 2.0 AND pl_orbeccen < 0.1 THEN 1 ELSE 0 END) AS strict_jupiter_analogs, "
        "SUM(CASE WHEN pl_orbsmax BETWEEN 4.0 AND 6.5 AND pl_bmassj BETWEEN 0.5 AND 2.0 AND pl_orbeccen < 0.1 AND st_mass BETWEEN 0.8 AND 1.2 THEN 1 ELSE 0 END) AS solar_jupiter_analogs "
        "FROM pscomppars"
    )
    tap_url = "https://exoplanetarchive.ipac.caltech.edu/TAP/sync?" + urllib.parse.urlencode(
        {"query": sql, "format": "json"}
    )
    exo_counts = fetch_json(tap_url)[0]

    # Live Crossref queries
    crossref_papers: dict[str, dict] = {}
    for key, doi in CANONICAL_DOIS:
        msg = fetch_json(f"https://api.crossref.org/works/{doi}")["message"]
        crossref_papers[key] = {
            "doi": doi,
            "title": (msg.get("title") or [""])[0],
            "citations": msg.get("is-referenced-by-count"),
            "container": (msg.get("container-title") or [""])[0],
        }
        time.sleep(0.25)

    # Deterministic detection-bias calculations around 1 M_sun, 1 R_sun star
    r_sun_au = 0.00465047
    a_jupiter_au = 5.2044
    a_hj_au = 0.05

    p_transit_jupiter_pct = 100.0 * (r_sun_au / a_jupiter_au)
    p_transit_hj_pct = 100.0 * (r_sun_au / a_hj_au)
    transit_prob_hj_to_cj_ratio = p_transit_hj_pct / p_transit_jupiter_pct

    # Orbital period P = a^(3/2) yr, 3 transits require >= 2 * P baseline
    p_jupiter_yr = a_jupiter_au ** 1.5
    three_transit_baseline_yr = 2.0 * p_jupiter_yr

    # Edge-on RV semi-amplitude K (m/s) for 1 M_J around 1 M_sun:
    # K = 28.4329 * (M_p / M_J) * (M_* / M_sun)^(-1/2) * (a / 1 AU)^(-1/2)
    k_jupiter_m_s = 28.4329 / math.sqrt(a_jupiter_au)
    k_hj_m_s = 28.4329 / math.sqrt(a_hj_au)
    raw_hj_to_cj_catalog_ratio = exo_counts["hot_jupiters"] / exo_counts["cold_jupiter_analogs"]

    results = {
        "problem_id": "ASTR-10008",
        "catalog_audit": {
            "title": a8["title"],
            "subfield": a8["subfield"],
            "verification_tier": a8["verification"]["tier"],
            "verification_adapter": a8["verification"]["adapter"],
            "verifier_repo": verifier_rel,
            "verifier_exists": verifier_exists,
            "sibling_overlap_astr_10009": by_id["ASTR-10009"]["title"],
        },
        "nasa_exoplanet_archive_pscomppars": exo_counts,
        "crossref_canonical_papers": crossref_papers,
        "detection_bias_calculations": {
            "raw_catalog_hot_to_cold_jupiter_ratio": round(raw_hj_to_cj_catalog_ratio, 2),
            "transit_pct_of_catalog": round(100.0 * exo_counts["transit_n"] / exo_counts["total_planets"], 2),
            "strict_jupiter_analog_pct_of_catalog": round(
                100.0 * exo_counts["strict_jupiter_analogs"] / exo_counts["total_planets"], 4
            ),
            "jupiter_geometric_transit_prob_pct": round(p_transit_jupiter_pct, 4),
            "hot_jupiter_0_05au_transit_prob_pct": round(p_transit_hj_pct, 2),
            "transit_geom_bias_hj_to_jupiter": round(transit_prob_hj_to_cj_ratio, 1),
            "jupiter_orbital_period_yr": round(p_jupiter_yr, 2),
            "min_3_transit_baseline_yr": round(three_transit_baseline_yr, 2),
            "jupiter_rv_semiamplitude_m_s": round(k_jupiter_m_s, 2),
            "hot_jupiter_0_05au_rv_semiamplitude_m_s": round(k_hj_m_s, 2),
        },
    }

    OUT_PATH.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
