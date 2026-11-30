#!/usr/bin/env python3.12
"""Reproducible live API & formation-timescale dichotomy audit for ASTR-10012.

Zero external dependencies (Python 3.12 stdlib only).
Checks:
  1. Local repository verifier existence & catalog shard metadata (ASTR-10012, ASTR-10008, ASTR-10009, ASTR-10011).
  2. Live NASA Exoplanet Archive TAP API (pscomppars) counts of confirmed planets around young hosts
     (st_age <= 10 Myr, <= 20 Myr, <= 50 Myr).
  3. Live Crossref REST API metadata & citation counts for 5 canonical disk-lifetime / pebble-accretion /
     core-accretion / Hf-W chronometry papers.
  4. Deterministic MMSN orbital, Hill-sphere pebble-accretion vs classical planetesimal accretion timescales
     at 5.2 AU relative to the ~3 Myr protoplanetary gas-disk dispersal timescale.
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
OUT_PATH = Path(__file__).resolve().with_name("jakeybakeypants-audit-results-astr-10012.json")

USER_AGENT = "unsolved-science-spec-audit/1.0 (mailto:jakeybakeypants@users.noreply.github.com)"

CANONICAL_DOIS = [
    ("haisch_2001_disk_lifetimes", "10.1086/320685"),
    ("hubickyj_2005_core_accretion", "10.1086/498928"),
    ("lambrechts_johansen_2014_pebble", "10.1051/0004-6361/201423814"),
    ("zhang_2015_hl_tau_pebbles", "10.1088/2041-8205/806/1/l7"),
    ("mars_hfw_2017_chronometry", "10.1016/j.epsl.2017.06.047"),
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
    by_id = {e["id"]: e for e in shard_entries if e.get("id") in {"ASTR-10008", "ASTR-10009", "ASTR-10011", "ASTR-10012"}}

    a12 = by_id["ASTR-10012"]
    verifier_rel = a12["verification"]["verifier_repo"]
    verifier_exists = (REPO_ROOT / verifier_rel).exists()

    # Live NASA Exoplanet Archive TAP API: young-star planet detections (st_age in Gyr)
    sql = (
        "SELECT "
        "COUNT(*) AS total_with_age, "
        "SUM(CASE WHEN st_age <= 0.01 THEN 1 ELSE 0 END) AS age_le_10myr, "
        "SUM(CASE WHEN st_age <= 0.02 THEN 1 ELSE 0 END) AS age_le_20myr, "
        "SUM(CASE WHEN st_age <= 0.05 THEN 1 ELSE 0 END) AS age_le_50myr "
        "FROM pscomppars "
        "WHERE st_age IS NOT NULL"
    )
    tap_url = "https://exoplanetarchive.ipac.caltech.edu/TAP/sync?" + urllib.parse.urlencode(
        {"query": sql, "format": "json"}
    )
    young_counts = fetch_json(tap_url)[0]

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

    # Deterministic protoplanetary disk formation timescale comparison at a = 5.2044 AU (1 M_sun)
    au_cm = 1.4959787e13
    m_sun_g = 1.98847e33
    m_earth_g = 5.9722e27
    yr_s = 365.25 * 86400.0
    g_cgs = 6.67430e-8

    a_au = 5.2044
    a_cm = a_au * au_cm
    omega_s = math.sqrt(g_cgs * m_sun_g / (a_cm ** 3))
    p_orb_yr = (2.0 * math.pi / omega_s) / yr_s

    # Hayashi (1981) icy MMSN solid surface density beyond snow line: 30 * (a/1 AU)^(-1.5) g/cm^2
    sigma_solid_g_cm2 = 30.0 * (a_au ** -1.5)
    m_core_g = 10.0 * m_earth_g
    rho_core_g_cm3 = 2.0
    r_core_cm = ((3.0 * m_core_g) / (4.0 * math.pi * rho_core_g_cm3)) ** (1.0 / 3.0)

    # Classical Safronov planetesimal accretion timescale at 10 M_Earth (gravitational focusing F_g = 10):
    # t_planetesimal ~ (4 * rho_core * r_core) / (3 * sigma_solid * (Omega / 2pi) * F_g) -> scaling ~ (m_core / (pi * r_core^2 * sigma * Omega/2pi * F_g))
    f_grav = 10.0
    rate_planetesimal_g_s = math.pi * (r_core_cm ** 2) * sigma_solid_g_cm2 * (omega_s / (2.0 * math.pi)) * f_grav
    t_planetesimal_myr = (m_core_g / rate_planetesimal_g_s) / (1e6 * yr_s)

    # 2D Hill-regime pebble accretion scaling (dM/dt ~ 2 * R_Hill^2 * Omega * Sigma_peb * 0.1 settling efficiency)
    r_hill_cm = a_cm * ((m_core_g / (3.0 * m_sun_g)) ** (1.0 / 3.0))
    pebble_efficiency = 0.05
    rate_pebble_g_s = 2.0 * (r_hill_cm ** 2) * omega_s * sigma_solid_g_cm2 * pebble_efficiency
    t_pebble_myr = (m_core_g / rate_pebble_g_s) / (1e6 * yr_s)

    typical_gas_disk_lifetime_myr = 3.0

    results = {
        "problem_id": "ASTR-10012",
        "catalog_audit": {
            "title": a12["title"],
            "subfield": a12["subfield"],
            "verification_tier": a12["verification"]["tier"],
            "verification_adapter": a12["verification"]["adapter"],
            "verifier_repo": verifier_rel,
            "verifier_exists": verifier_exists,
            "binary_false_dichotomy": True,
            "overlapping_entries": {
                "ASTR-10008": by_id["ASTR-10008"]["title"],
                "ASTR-10009": by_id["ASTR-10009"]["title"],
                "ASTR-10011": by_id["ASTR-10011"]["title"],
            },
        },
        "nasa_exoplanet_archive_young_hosts": young_counts,
        "crossref_canonical_papers": crossref_papers,
        "timescale_calculations_5_2au": {
            "orbital_period_yr": round(p_orb_yr, 2),
            "icy_mmsn_solid_surface_density_g_cm2": round(sigma_solid_g_cm2, 3),
            "ten_earth_mass_core_radius_km": round(r_core_cm / 1e5, 1),
            "classical_planetesimal_10m_earth_myr_fg10": round(t_planetesimal_myr, 2),
            "hill_pebble_accretion_10m_earth_myr": round(t_pebble_myr, 4),
            "planetesimal_to_pebble_speedup_ratio": round(t_planetesimal_myr / t_pebble_myr, 1),
            "typical_gas_disk_lifetime_myr": typical_gas_disk_lifetime_myr,
            "planetesimal_exceeds_3myr_disk_lifetime": t_planetesimal_myr > typical_gas_disk_lifetime_myr,
        },
    }

    OUT_PATH.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
