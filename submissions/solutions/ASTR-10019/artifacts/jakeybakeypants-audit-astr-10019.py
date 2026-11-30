#!/usr/bin/env python3.12
"""Reproducible live API & magnetic-buoyancy flux-emergence audit for ASTR-10019.

Zero external dependencies (Python 3.12 stdlib only).
Checks:
  1. Local repository verifier existence & catalog shard metadata (ASTR-10019, ASTR-10013).
  2. Live NOAA SWPC Solar Regions (solar_regions.json): computes Mount Wilson magnetic class breakdown
     (Beta/bipolar-multipolar vs Alpha/unipolar active regions) on the live solar disk.
  3. Live Crossref REST API metadata & citation counts for 5 canonical Hale/Parker/Babcock/emergence papers.
  4. Deterministic Parker (1955) magnetic-buoyancy rise speed, tachocline rise time, and Coriolis Rossby
     number comparison for equipartition (10^4 G) vs super-equipartition (10^5 G) toroidal flux tubes.
"""

from __future__ import annotations

import json
import math
import time
import urllib.error
import urllib.request
from collections import Counter
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[4]
SHARD_PATH = REPO_ROOT / "web" / "data" / "shards" / "physical-sciences.json"
OUT_PATH = Path(__file__).resolve().with_name("jakeybakeypants-audit-results-astr-10019.json")

USER_AGENT = "unsolved-science-spec-audit/1.0 (mailto:jakeybakeypants@users.noreply.github.com)"

CANONICAL_DOIS = [
    ("hale_nicholson_1925_polarity_law", "10.1086/142933"),
    ("parker_1955_toroidal_buoyancy", "10.1086/146010"),
    ("babcock_1961_solar_topology", "10.1086/147060"),
    ("cheung_isobe_2014_flux_emergence", "10.12942/lrsp-2014-3"),
    ("fan_2021_convection_zone_fields", "10.1007/s41116-021-00031-2"),
]


def fetch_json(url: str, retries: int = 3) -> dict | list:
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
    by_id = {e["id"]: e for e in shard_entries if e.get("id") in {"ASTR-10013", "ASTR-10019"}}

    a19 = by_id["ASTR-10019"]
    verifier_rel = a19["verification"]["verifier_repo"]
    verifier_exists = (REPO_ROOT / verifier_rel).exists()

    # Live NOAA SWPC solar_regions.json active-region Mount Wilson magnetic classifications
    sr_rows = fetch_json("https://services.swpc.noaa.gov/json/solar_regions.json")
    mag_counts = Counter((r.get("mag_class") or "UNKNOWN").upper() for r in sr_rows)
    total_regions = len(sr_rows)
    bipolar_or_complex = sum(c for k, c in mag_counts.items() if k.startswith("B"))
    unipolar_alpha = mag_counts.get("A", 0)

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

    # Deterministic tachocline flux-tube magnetic buoyancy vs Coriolis deflection
    # Base of convection zone: rho ~ 200 kg/m^3, H_p ~ 5.6e7 m, Delta_r = 0.30 R_sun ~ 2.09e8 m
    mu0 = 4.0 * math.pi * 1e-7
    rho_base = 200.0
    h_p_m = 5.6e7
    a_tube_m = 1.0e7
    delta_r_m = 2.09e8
    omega_sun = 2.865e-6  # rad/s (25.38 d sidereal)

    tube_regimes = {}
    for label, b_gauss in [("equipartition_1e4G", 1.0e4), ("super_equipartition_1e5G", 1.0e5)]:
        b_tesla = b_gauss * 1e-4
        v_a = b_tesla / math.sqrt(mu0 * rho_base)
        v_buoy = v_a * math.sqrt(a_tube_m / h_p_m)
        t_rise_days = (delta_r_m / v_buoy) / 86400.0
        # Buoyancy vs Coriolis Rossby number: Ro_rise = v_buoy / (2 * Omega * a_tube) or v_A / (2 * Omega * H_p)
        ro_coriolis = v_buoy / (2.0 * omega_sun * h_p_m)
        tube_regimes[label] = {
            "b_gauss": b_gauss,
            "alfven_speed_m_s": round(v_a, 1),
            "buoyant_rise_speed_m_s": round(v_buoy, 1),
            "cz_rise_time_days": round(t_rise_days, 1),
            "coriolis_rossby_number": round(ro_coriolis, 3),
        }

    results = {
        "problem_id": "ASTR-10019",
        "catalog_audit": {
            "title": a19["title"],
            "subfield": a19["subfield"],
            "verification_tier": a19["verification"]["tier"],
            "verification_adapter": a19["verification"]["adapter"],
            "verifier_repo": verifier_rel,
            "verifier_exists": verifier_exists,
            "inverted_framing_sometimes": "sometimes" in a19["title"].lower(),
            "parent_dynamo_astr_10013": by_id["ASTR-10013"]["title"],
        },
        "noaa_swpc_solar_regions_live": {
            "total_region_entries": total_regions,
            "mag_class_counts": dict(mag_counts),
            "bipolar_or_complex_beta_count": bipolar_or_complex,
            "bipolar_or_complex_pct": round(100.0 * bipolar_or_complex / total_regions, 2),
            "unipolar_alpha_count": unipolar_alpha,
            "unipolar_alpha_pct": round(100.0 * unipolar_alpha / total_regions, 2),
        },
        "crossref_canonical_papers": crossref_papers,
        "flux_emergence_calculations": tube_regimes,
    }

    OUT_PATH.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
