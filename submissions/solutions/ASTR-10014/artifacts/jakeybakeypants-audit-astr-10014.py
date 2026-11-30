#!/usr/bin/env python3.12
"""Reproducible live API & Rossby-number dynamo scaling audit for ASTR-10014.

Zero external dependencies (Python 3.12 stdlib only).
Checks:
  1. Local repository verifier existence & catalog shard metadata (ASTR-10014, ASTR-10013, ASTR-10015).
  2. Live NASA Exoplanet Archive TAP API counts of Sun-like host stars (0.8-1.2 M_sun, 5300-6200 K)
     with measured rotation periods st_rotp across fast (<10 d), intermediate (10-20 d), and solar/slow (>=20 d) bins.
  3. Live Crossref REST API metadata & citation counts for 5 canonical stellar-activity / Rossby-dynamo papers.
  4. Deterministic Wright et al. (2011) convective turnover time tau_c, Rossby number Ro, and X-ray saturation
     comparison across 1.0 M_sun (G2V), 0.6 M_sun (K5V), and 0.3 M_sun (fully convective M3V) at P_rot = 25.38 d.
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
OUT_PATH = Path(__file__).resolve().with_name("jakeybakeypants-audit-results-astr-10014.json")

USER_AGENT = "unsolved-science-spec-audit/1.0 (mailto:jakeybakeypants@users.noreply.github.com)"

CANONICAL_DOIS = [
    ("baliunas_1995_mt_wilson", "10.1086/175072"),
    ("lockwood_2007_solar_stellar_variability", "10.1086/516752"),
    ("wright_2011_rossby_dynamo", "10.1088/0004-637x/743/1/48"),
    ("metcalfe_2016_dynamo_transition", "10.3847/2041-8205/826/1/l2"),
    ("boro_saikia_2018_4454_cool_stars", "10.1051/0004-6361/201629518"),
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


def wright2011_tau_c_days(mass_msun: float) -> float:
    lm = math.log10(mass_msun)
    return 10.0 ** (1.16 - 1.49 * lm - 0.54 * (lm ** 2))


def main() -> None:
    shard_entries = json.loads(SHARD_PATH.read_text(encoding="utf-8"))
    by_id = {e["id"]: e for e in shard_entries if e.get("id") in {"ASTR-10013", "ASTR-10014", "ASTR-10015"}}

    a14 = by_id["ASTR-10014"]
    verifier_rel = a14["verification"]["verifier_repo"]
    verifier_exists = (REPO_ROOT / verifier_rel).exists()

    # Live NASA Exoplanet Archive TAP API: Sun-like hosts with measured rotation periods
    sql = (
        "SELECT "
        "COUNT(DISTINCT hostname) AS sunlike_hosts_with_prot, "
        "COUNT(DISTINCT CASE WHEN st_rotp < 10 THEN hostname END) AS fast_rotators_lt10d, "
        "COUNT(DISTINCT CASE WHEN st_rotp >= 10 AND st_rotp < 20 THEN hostname END) AS mid_rotators_10_20d, "
        "COUNT(DISTINCT CASE WHEN st_rotp >= 20 THEN hostname END) AS slow_solar_rotators_ge20d, "
        "AVG(st_rotp) AS mean_prot_days "
        "FROM pscomppars "
        "WHERE st_mass BETWEEN 0.8 AND 1.2 "
        "AND st_teff BETWEEN 5300 AND 6200 "
        "AND st_rotp IS NOT NULL"
    )
    tap_url = "https://exoplanetarchive.ipac.caltech.edu/TAP/sync?" + urllib.parse.urlencode(
        {"query": sql, "format": "json"}
    )
    rot_stats = fetch_json(tap_url)[0]

    crossref_papers: dict[str, dict] = {}
    for key, doi in CANONICAL_DOIS:
        msg = fetch_json(f"https://api.crossref.org/works/{doi}")["message"]
        crossref_papers[key] = {
            "doi": doi,
            "title": (msg.get("title") or [""])[0],
            "citations": msg.get("is-referenced-by-count"),
            "container": (msg.get("container-title") or [""])[0],
        }
        time.sleep(0.3)

    # Deterministic Wright et al. (2011) Rossby-number & unsaturated Lx/Lbol scaling at P_rot = 25.38 d
    # Saturated ceiling (Lx/Lbol)_sat = 10^(-3.13) for Ro <= Ro_sat = 0.13; beta = -2.18
    p_rot_sun_d = 25.38
    ro_sat = 0.13
    lx_sat = 10.0 ** -3.13
    beta = -2.18

    mass_grid = [("solar_g2v_1_0msun", 1.0), ("k5v_0_6msun", 0.6), ("fully_conv_m3v_0_3msun", 0.3)]
    dynamo_scaling: dict[str, dict] = {}
    for label, m_star in mass_grid:
        tau_c = wright2011_tau_c_days(m_star)
        ro = p_rot_sun_d / tau_c
        lx_lbol = lx_sat if ro <= ro_sat else lx_sat * ((ro / ro_sat) ** beta)
        dynamo_scaling[label] = {
            "mass_msun": m_star,
            "tau_c_days": round(tau_c, 2),
            "rossby_number_at_25_38d": round(ro, 3),
            "predicted_lx_lbol": float(f"{lx_lbol:.3e}"),
        }

    solar_lx = dynamo_scaling["solar_g2v_1_0msun"]["predicted_lx_lbol"]
    m3_lx = dynamo_scaling["fully_conv_m3v_0_3msun"]["predicted_lx_lbol"]

    results = {
        "problem_id": "ASTR-10014",
        "catalog_audit": {
            "title": a14["title"],
            "subfield": a14["subfield"],
            "verification_tier": a14["verification"]["tier"],
            "verification_adapter": a14["verification"]["adapter"],
            "verifier_repo": verifier_rel,
            "verifier_exists": verifier_exists,
            "compound_two_part_question": True,
            "sibling_overlap": {
                "ASTR-10013": by_id["ASTR-10013"]["title"],
                "ASTR-10015": by_id["ASTR-10015"]["title"],
            },
        },
        "nasa_exoplanet_archive_sunlike_rotators": {
            "sunlike_hosts_with_prot": rot_stats["sunlike_hosts_with_prot"],
            "fast_rotators_lt10d": rot_stats["fast_rotators_lt10d"],
            "mid_rotators_10_20d": rot_stats["mid_rotators_10_20d"],
            "slow_solar_rotators_ge20d": rot_stats["slow_solar_rotators_ge20d"],
            "mean_prot_days": round(float(rot_stats["mean_prot_days"]), 2),
        },
        "crossref_canonical_papers": crossref_papers,
        "rossby_dynamo_calculations": {
            "solar_sidereal_period_days": p_rot_sun_d,
            "wright2011_ro_sat": ro_sat,
            "wright2011_beta": beta,
            "by_stellar_mass": dynamo_scaling,
            "m3v_to_g2v_lx_lbol_ratio_at_same_prot": round(m3_lx / solar_lx, 1),
        },
    }

    OUT_PATH.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
