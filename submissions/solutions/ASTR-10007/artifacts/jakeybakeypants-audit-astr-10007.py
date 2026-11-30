#!/usr/bin/env python3.12
"""Reproducible live API & deterministic orbital-dynamics audit for ASTR-10007.

Zero external dependencies (Python 3.12 stdlib only).
Checks:
  1. Local repository verifier existence & catalog shard metadata (ASTR-10007, ASTR-10005, ASTR-10006).
  2. Live NASA JPL Horizons API for Saturn (699) and Iapetus (608).
  3. Live Crossref REST API metadata & citation counts for 5 canonical exogenic ring/subsatellite papers.
  4. Deterministic Hill sphere, Saturn-ring separation, ridge mass/equivalent-subsatellite radius, and grazing infall speed.
"""

from __future__ import annotations

import json
import math
import re
import time
import urllib.error
import urllib.request
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[4]
SHARD_PATH = REPO_ROOT / "web" / "data" / "shards" / "physical-sciences.json"
OUT_PATH = Path(__file__).resolve().with_name("jakeybakeypants-audit-results-astr-10007.json")

USER_AGENT = "unsolved-science-spec-audit/1.0 (mailto:jakeybakeypants@users.noreply.github.com)"

CANONICAL_DOIS = [
    ("ip_2006_ring_origin", "10.1029/2005gl025386"),
    ("levison_2011_subsatellite", "10.1016/j.icarus.2011.05.031"),
    ("dombard_2012_delayed_subsatellite", "10.1029/2011je004010"),
    ("rivera_valentin_2014_topography", "10.1016/j.icarus.2014.04.025"),
    ("stickle_roberts_2018_exogenic", "10.1016/j.icarus.2018.01.017"),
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


def parse_horizons(text: str) -> dict[str, float | str]:
    parsed: dict[str, float | str] = {}
    patterns = {
        "radius_km": r"(?:Vol\. Mean Radius|Mean\s+Radius|Radius)\s*\(km\)\s*=\s*([0-9.]+)",
        "density_g_cm3": r"Density \(g/cm\^3\)\s*=\s*([0-9.]+)",
        "gm_km3_s2": r"GM(?:\s*\(km\^3/s\^2\))?\s*=\s*([0-9.]+)",
        "semi_major_axis_1e3_km": r"Semi-major axis, a \(km\)\s*=\s*([0-9.]+)",
        "orbital_period_days": r"Orbital period\s*=\s*([0-9.]+)\s*d",
        "inclination_deg": r"Inclination, i\s*\(deg\)\s*=\s*([0-9.]+)",
    }
    for key, pat in patterns.items():
        m = re.search(pat, text)
        if m:
            parsed[key] = float(m.group(1))
    # Saturn mass in 10^26 kg if present
    m_sat = re.search(r"Mass\s*x10\^26\s*\(kg\)\s*=\s*([0-9.]+)", text)
    if m_sat:
        parsed["mass_1e26_kg"] = float(m_sat.group(1))
    return parsed


def main() -> None:
    shard_entries = json.loads(SHARD_PATH.read_text(encoding="utf-8"))
    by_id = {e["id"]: e for e in shard_entries if e.get("id") in {"ASTR-10005", "ASTR-10006", "ASTR-10007"}}

    a7 = by_id["ASTR-10007"]
    verifier_rel = a7["verification"]["verifier_repo"]
    verifier_exists = (REPO_ROOT / verifier_rel).exists()

    iapetus = parse_horizons(
        fetch_json(
            "https://ssd.jpl.nasa.gov/api/horizons.api?format=json&COMMAND=%27608%27&OBJ_DATA=%27YES%27&MAKE_EPHEM=%27NO%27"
        ).get("result", "")
    )
    saturn = parse_horizons(
        fetch_json(
            "https://ssd.jpl.nasa.gov/api/horizons.api?format=json&COMMAND=%27699%27&OBJ_DATA=%27YES%27&MAKE_EPHEM=%27NO%27"
        ).get("result", "")
    )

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

    # Deterministic exogenic dynamics & ridge mass budget
    r_iap_km = float(iapetus["radius_km"])
    rho_g_cm3 = float(iapetus["density_g_cm3"])
    gm_iap_km3_s2 = float(iapetus["gm_km3_s2"])
    a_iap_km = float(iapetus["semi_major_axis_1e3_km"]) * 1000.0
    m_iap_kg = (gm_iap_km3_s2 * 1e9) / 6.67430e-11

    # Saturn GM from live Horizons mass (or fallback via G * M_saturn)
    if "mass_1e26_kg" in saturn:
        gm_sat_km3_s2 = 6.67430e-11 * (float(saturn["mass_1e26_kg"]) * 1e26) / 1e9
    else:
        gm_sat_km3_s2 = float(saturn["gm_km3_s2"])

    # Hill sphere of Iapetus around Saturn: r_H = a * (GM_iap / (3 * GM_sat))^(1/3)
    hill_radius_km = a_iap_km * ((gm_iap_km3_s2 / (3.0 * gm_sat_km3_s2)) ** (1.0 / 3.0))
    hill_radius_in_r_iap = hill_radius_km / r_iap_km

    # Rigid-body Roche limit around Iapetus for equal-density icy ring/subsatellite: ~2.456 * R_iap
    roche_limit_km = 2.456 * r_iap_km

    # Saturn main A-ring outer edge (~136,775 km) vs Iapetus orbit
    saturn_a_ring_outer_km = 136775.0
    saturn_ring_to_iapetus_gap_km = a_iap_km - saturn_a_ring_outer_km
    saturn_ring_to_iapetus_ratio = a_iap_km / saturn_a_ring_outer_km

    # Ridge mass estimate: triangular prism L = 1600 km, h = 15 km, w = 100 km
    ridge_vol_km3 = 0.5 * 100.0 * 15.0 * 1600.0
    rho_kg_km3 = rho_g_cm3 * 1e12  # 1 g/cm^3 = 10^12 kg/km^3
    ridge_mass_kg = ridge_vol_km3 * rho_kg_km3
    ridge_mass_fraction_pct = 100.0 * ridge_mass_kg / m_iap_kg
    eq_subsat_radius_km = ((3.0 * ridge_vol_km3) / (4.0 * math.pi)) ** (1.0 / 3.0)

    # Grazing equatorial orbital speed vs Saturn-orbit Keplerian speed at Iapetus
    v_grazing_iap_km_s = math.sqrt(gm_iap_km3_s2 / r_iap_km)
    v_kepler_around_sat_km_s = math.sqrt(gm_sat_km3_s2 / a_iap_km)

    results = {
        "problem_id": "ASTR-10007",
        "catalog_audit": {
            "title": a7["title"],
            "dangling_anaphor_the_mountains": "the mountains" in a7["title"].lower(),
            "conflates_saturn_rings_and_iapetus_ring": "rings of saturn or its ring" in a7["title"].lower(),
            "subfield": a7["subfield"],
            "verification_tier": a7["verification"]["tier"],
            "verification_adapter": a7["verification"]["adapter"],
            "verifier_repo": verifier_rel,
            "verifier_exists": verifier_exists,
            "shared_source_url_with_astr_10005": a7["sources"][0]["url"] == by_id["ASTR-10005"]["sources"][0]["url"],
        },
        "horizons_iapetus_608": iapetus,
        "horizons_saturn_699": saturn,
        "crossref_canonical_papers": crossref_papers,
        "physics_calculations": {
            "iapetus_hill_radius_km": round(hill_radius_km, 1),
            "iapetus_hill_radius_in_r_iap": round(hill_radius_in_r_iap, 2),
            "iapetus_roche_limit_km": round(roche_limit_km, 1),
            "saturn_a_ring_to_iapetus_gap_km": round(saturn_ring_to_iapetus_gap_km, 1),
            "iapetus_orbit_to_saturn_ring_ratio": round(saturn_ring_to_iapetus_ratio, 2),
            "ridge_prism_volume_km3": round(ridge_vol_km3, 1),
            "ridge_mass_kg": float(f"{ridge_mass_kg:.4e}"),
            "ridge_mass_pct_of_iapetus": round(ridge_mass_fraction_pct, 4),
            "equivalent_subsatellite_radius_km": round(eq_subsat_radius_km, 2),
            "grazing_surface_orbital_speed_km_s": round(v_grazing_iap_km_s, 4),
            "iapetus_orbital_speed_around_saturn_km_s": round(v_kepler_around_sat_km_s, 4),
        },
    }

    OUT_PATH.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
