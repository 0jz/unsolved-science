#!/usr/bin/env python3.12
"""Reproducible live API & architectural censoring audit for ASTR-10009.

Zero external dependencies (Python 3.12 stdlib only).
Checks:
  1. Local repository verifier existence & catalog shard metadata (ASTR-10009, ASTR-10008, ASTR-10011).
  2. Live NASA Exoplanet Archive TAP API (pscomppars) multiplicity distribution (sy_pnum = 1..8)
     and multi-planet transit vs RV counts.
  3. Live Crossref REST API metadata & citation counts for 5 canonical planetary-architecture papers.
  4. Deterministic mutual-inclination transit-censoring geometry showing how multi-planet architectures
     collapse into apparent sy_pnum = 1 single-planet detections under transit surveys.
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
OUT_PATH = Path(__file__).resolve().with_name("jakeybakeypants-audit-results-astr-10009.json")

USER_AGENT = "unsolved-science-spec-audit/1.0 (mailto:jakeybakeypants@users.noreply.github.com)"

CANONICAL_DOIS = [
    ("weiss_2018_peas_in_a_pod", "10.3847/1538-3881/aa9ff6"),
    ("millholland_2017_uniformity", "10.3847/2041-8213/aa9714"),
    ("mishra_2023_four_classes", "10.1051/0004-6361/202243751"),
    ("gilbert_fabrycky_similarity_2021", "10.1051/0004-6361/202140699"),
    ("arch_classification_2025", "10.3847/1538-3881/adabdb"),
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
    by_id = {e["id"]: e for e in shard_entries if e.get("id") in {"ASTR-10008", "ASTR-10009", "ASTR-10011"}}

    a9 = by_id["ASTR-10009"]
    verifier_rel = a9["verification"]["verifier_repo"]
    verifier_exists = (REPO_ROOT / verifier_rel).exists()

    # Live NASA Exoplanet Archive TAP API multiplicity breakdown
    sql = (
        "SELECT "
        "sy_pnum, "
        "COUNT(DISTINCT hostname) AS n_systems, "
        "SUM(CASE WHEN discoverymethod = 'Transit' THEN 1 ELSE 0 END) AS transit_planets, "
        "SUM(CASE WHEN discoverymethod = 'Radial Velocity' THEN 1 ELSE 0 END) AS rv_planets "
        "FROM pscomppars "
        "GROUP BY sy_pnum "
        "ORDER BY sy_pnum"
    )
    tap_url = "https://exoplanetarchive.ipac.caltech.edu/TAP/sync?" + urllib.parse.urlencode(
        {"query": sql, "format": "json"}
    )
    mult_rows = fetch_json(tap_url)

    total_systems = sum(r["n_systems"] for r in mult_rows)
    single_systems = next(r["n_systems"] for r in mult_rows if r["sy_pnum"] == 1)
    multi_systems = total_systems - single_systems
    max_pnum = max(r["sy_pnum"] for r in mult_rows)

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

    # Deterministic transit mutual-inclination censoring calculation:
    # Inner planet at P1 = 10 d, outer at P2 = 100 d around 1 M_sun, 1 R_sun star
    r_sun_au = 0.00465047
    a1_au = (10.0 / 365.25) ** (2.0 / 3.0)
    a2_au = (100.0 / 365.25) ** (2.0 / 3.0)
    max_coplanar_incl_deg = math.degrees(math.atan(r_sun_au / a2_au))
    # Vertical chord offset at a2 for mutual inclination delta_i = 5 deg in stellar radii
    offset_5deg_r_sun = (a2_au * math.sin(math.radians(5.0))) / r_sun_au

    results = {
        "problem_id": "ASTR-10009",
        "catalog_audit": {
            "title": a9["title"],
            "subfield": a9["subfield"],
            "scinet_subfield_id": a9["scinet_subfield_id"],
            "subfield_misclassified": a9["subfield"] != "Astrophysics & Cosmology",
            "parent_sibling_astr_10008_subfield": by_id["ASTR-10008"]["subfield"],
            "verification_tier": a9["verification"]["tier"],
            "verification_adapter": a9["verification"]["adapter"],
            "verifier_repo": verifier_rel,
            "verifier_exists": verifier_exists,
            "overlapping_entries": {
                "ASTR-10008": by_id["ASTR-10008"]["title"],
                "ASTR-10011": by_id["ASTR-10011"]["title"],
            },
        },
        "nasa_exoplanet_archive_multiplicity": {
            "total_host_systems": total_systems,
            "apparent_single_planet_systems": single_systems,
            "apparent_single_pct": round(100.0 * single_systems / total_systems, 2),
            "multi_planet_systems": multi_systems,
            "multi_planet_pct": round(100.0 * multi_systems / total_systems, 2),
            "max_observed_multiplicity": max_pnum,
            "by_sy_pnum": mult_rows,
        },
        "crossref_canonical_papers": crossref_papers,
        "censoring_calculations": {
            "a_10d_au": round(a1_au, 4),
            "a_100d_au": round(a2_au, 4),
            "max_coplanar_incl_at_100d_deg": round(max_coplanar_incl_deg, 3),
            "chord_offset_at_100d_for_5deg_in_r_sun": round(offset_5deg_r_sun, 2),
        },
    }

    OUT_PATH.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
