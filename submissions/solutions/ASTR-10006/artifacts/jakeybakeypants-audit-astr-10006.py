#!/usr/bin/env python3.12
"""Reproducible live API & deterministic geophysics audit for ASTR-10006.

Zero external dependencies (Python 3.12 stdlib only).
Checks:
  1. Local repository verifier existence & catalog shard metadata (ASTR-10006, ASTR-10005, ASTR-10007).
  2. Live NASA JPL Horizons API for Iapetus (608) and negative-control moon Rhea (605).
  3. Live Crossref REST API metadata & citation counts for 5 canonical endogenic/thermal-rotational papers.
  4. Deterministic despinning membrane stress, fossil-spin flattening, and Rhea vs Iapetus tidal torque scaling.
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
OUT_PATH = Path(__file__).resolve().with_name("jakeybakeypants-audit-results-astr-10006.json")

USER_AGENT = "unsolved-science-spec-audit/1.0 (mailto:jakeybakeypants@users.noreply.github.com)"

CANONICAL_DOIS = [
    ("castillo_rogez_2007_geophysics", "10.1016/j.icarus.2007.02.018"),
    ("castillo_rogez_2009_al26", "10.1016/j.icarus.2009.07.025"),
    ("robuchon_2010_contraction", "10.1016/j.icarus.2010.06.025"),
    ("castillo_rogez_2011_tidal", "10.1029/2010je003664"),
    ("lithospheric_folding_2018", "10.1016/j.icarus.2017.10.033"),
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


def parse_horizons_sat(text: str) -> dict[str, float | str]:
    parsed: dict[str, float | str] = {}
    patterns = {
        "radius_km": r"(?:Mean\s+)?Radius \(km\)\s*=\s*([0-9.]+)",
        "density_g_cm3": r"Density \(g/cm\^3\)\s*=\s*([0-9.]+)",
        "gm_km3_s2": r"GM \(km\^3/s\^2\)\s*=\s*([0-9.]+)",
        "semi_major_axis_1e3_km": r"Semi-major axis, a \(km\)\s*=\s*([0-9.]+)",
        "orbital_period_days": r"Orbital period\s*=\s*([0-9.]+)\s*d",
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

    a6 = by_id["ASTR-10006"]
    verifier_rel = a6["verification"]["verifier_repo"]
    verifier_exists = (REPO_ROOT / verifier_rel).exists()

    # Live NASA JPL Horizons queries: Iapetus (608) & Rhea (605)
    iapetus = parse_horizons_sat(
        fetch_json(
            "https://ssd.jpl.nasa.gov/api/horizons.api?format=json&COMMAND=%27608%27&OBJ_DATA=%27YES%27&MAKE_EPHEM=%27NO%27"
        ).get("result", "")
    )
    rhea = parse_horizons_sat(
        fetch_json(
            "https://ssd.jpl.nasa.gov/api/horizons.api?format=json&COMMAND=%27605%27&OBJ_DATA=%27YES%27&MAKE_EPHEM=%27NO%27"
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

    # Deterministic endogenic despinning & negative-control calculations
    r_i_m = float(iapetus["radius_km"]) * 1000.0
    gm_i_m3_s2 = float(iapetus["gm_km3_s2"]) * 1e9
    p_i_s = float(iapetus["orbital_period_days"]) * 86400.0
    a_i_km = float(iapetus["semi_major_axis_1e3_km"]) * 1000.0

    r_r_km = float(rhea["radius_km"])
    a_r_km = float(rhea["semi_major_axis_1e3_km"]) * 1000.0

    # Synchronous vs observed Cassini fossil flattening (delta_R = 34.7 km)
    omega_sync = 2.0 * math.pi / p_i_s
    f_sync = 1.25 * (omega_sync ** 2) * (r_i_m ** 3) / gm_i_m3_s2
    delta_r_obs_m = 34700.0
    f_obs = delta_r_obs_m / r_i_m
    delta_f = f_obs - f_sync

    # Elastic membrane despinning stress scale: sigma ~ E / (1 - nu) * (delta_f / 3)
    # Using polycrystalline water ice E = 9.0 GPa, nu = 0.33
    e_ice_gpa = 9.0
    nu_ice = 0.33
    elastic_membrane_stress_mpa = (e_ice_gpa * 1000.0 / (1.0 - nu_ice)) * (delta_f / 3.0)
    ice_failure_strength_mpa = 5.0  # representative 1-10 MPa icy lithospheric strength
    unrelaxed_stress_to_strength_ratio = elastic_membrane_stress_mpa / ice_failure_strength_mpa

    # Tidal despinning torque scaling ~ (R^5 / a^6) for comparable k2/Q
    tidal_torque_rhea_vs_iapetus = ((r_r_km / float(iapetus["radius_km"])) ** 5) * ((a_i_km / a_r_km) ** 6)

    results = {
        "problem_id": "ASTR-10006",
        "catalog_audit": {
            "title": a6["title"],
            "dangling_anaphor_the_mountains": "the mountains" in a6["title"].lower(),
            "subfield": a6["subfield"],
            "parent_subfield": by_id["ASTR-10005"]["subfield"],
            "subfield_mismatch_with_parent": a6["subfield"] != by_id["ASTR-10005"]["subfield"],
            "verification_tier": a6["verification"]["tier"],
            "verification_adapter": a6["verification"]["adapter"],
            "verifier_repo": verifier_rel,
            "verifier_exists": verifier_exists,
            "shared_source_url": a6["sources"][0]["url"] == by_id["ASTR-10005"]["sources"][0]["url"],
        },
        "horizons_iapetus_608": iapetus,
        "horizons_rhea_605": rhea,
        "crossref_canonical_papers": crossref_papers,
        "physics_calculations": {
            "iapetus_synchronous_flattening": round(f_sync, 8),
            "iapetus_fossil_flattening_at_34_7km": round(f_obs, 5),
            "despinning_delta_f": round(delta_f, 5),
            "unrelaxed_despinning_membrane_stress_mpa": round(elastic_membrane_stress_mpa, 1),
            "stress_to_5mpa_ice_strength_ratio": round(unrelaxed_stress_to_strength_ratio, 1),
            "rhea_to_iapetus_semi_major_axis_ratio": round(a_r_km / a_i_km, 4),
            "rhea_to_iapetus_tidal_torque_ratio": round(tidal_torque_rhea_vs_iapetus, 1),
        },
    }

    OUT_PATH.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
