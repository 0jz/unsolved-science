#!/usr/bin/env python3.12
"""Reproducible live API & deterministic physics audit for ASTR-10005 (Iapetus equatorial ridge).

Zero external dependencies (Python 3.12 stdlib only).
Checks:
  1. Local repository verifier existence & catalog shard metadata (ASTR-10005, ASTR-10006, ASTR-10007).
  2. Live NASA JPL Horizons API (body 608: Iapetus) physical & orbital constants.
  3. Live Crossref REST API metadata & citation counts for 5 canonical Iapetus ridge papers.
  4. Deterministic hydrostatic flattening, grazing-ring orbital velocity, and specification-loophole metrics.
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
OUT_PATH = Path(__file__).resolve().with_name("jakeybakeypants-audit-results-astr-10005.json")

USER_AGENT = "unsolved-science-spec-audit/1.0 (mailto:jakeybakeypants@users.noreply.github.com)"

CANONICAL_DOIS = [
    ("porco_2005_cassini", "10.1126/science.1107981"),
    ("ip_2006_ring_origin", "10.1029/2005gl025386"),
    ("castillo_rogez_2007_geophysics", "10.1016/j.icarus.2007.02.018"),
    ("levison_2011_subsatellite", "10.1016/j.icarus.2011.05.031"),
    ("dombard_2012_delayed_subsatellite", "10.1029/2011je004010"),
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


def parse_horizons_iapetus(text: str) -> dict[str, float | str]:
    parsed: dict[str, float | str] = {}
    patterns = {
        "radius_km": r"Radius \(km\)\s*=\s*([0-9.]+)",
        "density_g_cm3": r"Density \(g/cm\^3\)\s*=\s*([0-9.]+)",
        "gm_km3_s2": r"GM \(km\^3/s\^2\)\s*=\s*([0-9.]+)",
        "orbital_period_days": r"Orbital period\s*=\s*([0-9.]+)\s*d",
        "eccentricity": r"Eccentricity, e\s*=\s*([0-9.]+)",
    }
    for key, pat in patterns.items():
        m = re.search(pat, text)
        if m:
            parsed[key] = float(m.group(1))
    if "Rotational period = Synchronous" in text:
        parsed["rotational_period"] = "Synchronous"
    return parsed


def main() -> None:
    shard_entries = json.loads(SHARD_PATH.read_text(encoding="utf-8"))
    by_id = {e["id"]: e for e in shard_entries if e.get("id") in {"ASTR-10005", "ASTR-10006", "ASTR-10007"}}

    a5 = by_id["ASTR-10005"]
    verifier_rel = a5["verification"]["verifier_repo"]
    verifier_exists = (REPO_ROOT / verifier_rel).exists()

    # Live NASA JPL Horizons query for Iapetus (NAIF/Horizons ID 608)
    horizons_url = (
        "https://ssd.jpl.nasa.gov/api/horizons.api"
        "?format=json&COMMAND=%27608%27&OBJ_DATA=%27YES%27&MAKE_EPHEM=%27NO%27"
    )
    horizons_raw = fetch_json(horizons_url)
    iapetus = parse_horizons_iapetus(horizons_raw.get("result", ""))

    # Fallback-safe extracted values from live Horizons response
    r_km = float(iapetus["radius_km"])
    gm_km3_s2 = float(iapetus["gm_km3_s2"])
    p_orb_days = float(iapetus["orbital_period_days"])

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

    # Deterministic geophysical & orbital mechanics calculations
    r_m = r_km * 1000.0
    gm_m3_s2 = gm_km3_s2 * 1e9
    g_surface_m_s2 = gm_m3_s2 / (r_m ** 2)
    v_circ_km_s = math.sqrt(gm_km3_s2 / r_km)
    v_esc_km_s = math.sqrt(2.0 * gm_km3_s2 / r_km)

    # Hydrostatic equilibrium flattening (uniform-density Maclaurin / fluid-limit):
    # f = (5/4) * (omega^2 * R^3) / GM, delta_R = f * R
    p_sync_s = p_orb_days * 86400.0
    omega_sync = 2.0 * math.pi / p_sync_s
    f_sync = 1.25 * (omega_sync ** 2) * (r_m ** 3) / gm_m3_s2
    delta_r_sync_m = f_sync * r_m

    # Observed Cassini fossil bulge flattening: a - c ~ 34.7 km (747.1 - 712.4 km, Castillo-Rogez et al. 2007)
    delta_r_obs_km = 34.7
    f_obs = delta_r_obs_km / r_km
    omega_fossil = math.sqrt((4.0 / 5.0) * f_obs * gm_m3_s2 / (r_m ** 3))
    p_fossil_hr = (2.0 * math.pi / omega_fossil) / 3600.0

    # Ridge scale vs radius (typical peak height ~13-20 km, width ~70-200 km)
    ridge_height_km = 20.0
    ridge_to_radius_pct = 100.0 * ridge_height_km / r_km
    ridge_to_sync_bulge_ratio = (ridge_height_km * 1000.0) / delta_r_sync_m

    results = {
        "problem_id": "ASTR-10005",
        "catalog_audit": {
            "subfield": a5.get("subfield"),
            "scinet_subfield_id": a5.get("scinet_subfield_id"),
            "subfield_misclassified": a5.get("subfield") != "Planetary Science",
            "verification_tier": a5["verification"]["tier"],
            "verification_adapter": a5["verification"]["adapter"],
            "verifier_repo": verifier_rel,
            "verifier_exists": verifier_exists,
            "sibling_fragments": {
                pid: {
                    "title": by_id[pid]["title"],
                    "subfield": by_id[pid]["subfield"],
                    "source_url": by_id[pid]["sources"][0]["url"],
                }
                for pid in ("ASTR-10006", "ASTR-10007")
            },
        },
        "horizons_iapetus_608": iapetus,
        "crossref_canonical_papers": crossref_papers,
        "physics_calculations": {
            "surface_gravity_m_s2": round(g_surface_m_s2, 4),
            "surface_circular_velocity_km_s": round(v_circ_km_s, 4),
            "escape_velocity_km_s": round(v_esc_km_s, 4),
            "synchronous_hydrostatic_flattening": round(f_sync, 8),
            "synchronous_equatorial_bulge_m": round(delta_r_sync_m, 2),
            "observed_fossil_bulge_km": delta_r_obs_km,
            "implied_uniform_fossil_spin_hr": round(p_fossil_hr, 2),
            "ridge_peak_20km_pct_of_radius": round(ridge_to_radius_pct, 2),
            "ridge_to_sync_bulge_ratio": round(ridge_to_sync_bulge_ratio, 1),
        },
    }

    OUT_PATH.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
