#!/usr/bin/env python3.12
"""Reproducible live API & CME Bz / super-storm lead-time audit for ASTR-10018.

Zero external dependencies (Python 3.12 stdlib only).
Checks:
  1. Local repository verifier existence & catalog shard metadata (ASTR-10018).
  2. Live NOAA SWPC Real-Time Solar Wind L1 (rtsw_mag_1m.json, rtsw_wind_1m.json) and
     Kyoto Dst (kyoto-dst.json) baseline measurements.
  3. Live Crossref REST API metadata & citation counts for 5 canonical geomagnetic storm / CME Bz papers.
  4. Deterministic Burton et al. (1975) Dst integration and L1 ballistic lead-time calculation showing
     the ~13.9 min L1 nowcast loophole for 1,800 km/s Carrington-class super-storms.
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
OUT_PATH = Path(__file__).resolve().with_name("jakeybakeypants-audit-results-astr-10018.json")

USER_AGENT = "unsolved-science-spec-audit/1.0 (mailto:jakeybakeypants@users.noreply.github.com)"

CANONICAL_DOIS = [
    ("dungey_1961_imf_reconnection", "10.1103/PhysRevLett.6.47"),
    ("burton_1975_dst_relation", "10.1029/JA080i031p04204"),
    ("may_1997_magnetic_cloud", "10.1029/2000ja000021"),
    ("riley_2012_extreme_events", "10.1029/2011sw000734"),
    ("savani_2015_predicting_bz", "10.1002/2015sw001171"),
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


def burton_dst_6hr(v_km_s: float, bs_nt: float, tau_hr: float = 7.7) -> tuple[float, float, float]:
    """Burton et al. (1975) convection electric field Ey (mV/m), 6-hr Dst*, and equilibrium Dst*."""
    ey_mv_m = v_km_s * bs_nt * 1e-3
    q_nt_hr = -4.4 * max(0.0, ey_mv_m - 0.5)
    dst_eq = q_nt_hr * tau_hr
    dst_6hr = dst_eq * (1.0 - math.exp(-6.0 / tau_hr))
    return round(ey_mv_m, 2), round(dst_6hr, 1), round(dst_eq, 1)


def main() -> None:
    shard_entries = json.loads(SHARD_PATH.read_text(encoding="utf-8"))
    a18 = next(e for e in shard_entries if e.get("id") == "ASTR-10018")
    verifier_rel = a18["verification"]["verifier_repo"]
    verifier_exists = (REPO_ROOT / verifier_rel).exists()

    # Live NOAA SWPC L1 solar wind & Kyoto Dst
    mag_rows = [r for r in fetch_json("https://services.swpc.noaa.gov/json/rtsw/rtsw_mag_1m.json") if r.get("active") and r.get("bz_gsm") is not None]
    wind_rows = [r for r in fetch_json("https://services.swpc.noaa.gov/json/rtsw/rtsw_wind_1m.json") if r.get("active") and r.get("proton_speed") is not None]
    dst_rows = fetch_json("https://services.swpc.noaa.gov/products/kyoto-dst.json")

    latest_mag = mag_rows[0]
    latest_wind = wind_rows[0]
    latest_dst = dst_rows[-1]
    min_dst_7d = min(int(r["dst"]) for r in dst_rows)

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

    # Deterministic lead-time and Burton Dst comparisons
    d_l1_km = 1.5e6
    au_km = 1.4959787e8

    v_live = float(latest_wind["proton_speed"])
    bz_live = float(latest_mag["bz_gsm"])
    l1_lead_live_min = (d_l1_km / v_live) / 60.0

    # Extreme G5 / Carrington-class ICME: V = 1800 km/s, Bz_GSM = -50 nT (Bs = 50 nT)
    v_super = 1800.0
    bs_super = 50.0
    l1_lead_super_min = (d_l1_km / v_super) / 60.0
    sun_earth_transit_hr = (au_km / v_super) / 3600.0
    ey_super, dst_6hr_super, dst_eq_super = burton_dst_6hr(v_super, bs_super)

    # Moderate storm ICME: V = 750 km/s, Bs = 20 nT
    ey_mod, dst_6hr_mod, dst_eq_mod = burton_dst_6hr(750.0, 20.0)
    l1_lead_mod_min = (d_l1_km / 750.0) / 60.0

    # Russell-McPherron seasonal coordinate projection: Earth's 23.44 deg + 11 deg dipole tilt (~30 deg max)
    rm_projection_sin30 = round(math.sin(math.radians(30.0)), 3)

    results = {
        "problem_id": "ASTR-10018",
        "catalog_audit": {
            "title": a18["title"],
            "subfield": a18["subfield"],
            "verification_tier": a18["verification"]["tier"],
            "verification_adapter": a18["verification"]["adapter"],
            "verifier_repo": verifier_rel,
            "verifier_exists": verifier_exists,
            "compound_two_part_question": True,
        },
        "noaa_swpc_live": {
            "mag_time_tag": latest_mag.get("time_tag"),
            "bt_nt": latest_mag.get("bt"),
            "bz_gsm_nt": bz_live,
            "proton_speed_km_s": v_live,
            "kyoto_dst_latest_time": latest_dst.get("time_tag"),
            "kyoto_dst_latest_nt": latest_dst.get("dst"),
            "kyoto_dst_7d_min_nt": min_dst_7d,
        },
        "crossref_canonical_papers": crossref_papers,
        "geomagnetic_storm_calculations": {
            "l1_distance_km": d_l1_km,
            "l1_lead_time_live_min": round(l1_lead_live_min, 1),
            "moderate_icme_750kms_20nt": {
                "l1_lead_time_min": round(l1_lead_mod_min, 1),
                "ey_mv_m": ey_mod,
                "burton_dst_6hr_nt": dst_6hr_mod,
                "burton_dst_eq_nt": dst_eq_mod,
            },
            "superstorm_icme_1800kms_50nt": {
                "l1_lead_time_min": round(l1_lead_super_min, 1),
                "sun_earth_transit_hr": round(sun_earth_transit_hr, 1),
                "ey_mv_m": ey_super,
                "burton_dst_6hr_nt": dst_6hr_super,
                "burton_dst_eq_nt": dst_eq_super,
            },
            "russell_mcpherron_by_to_bz_max_sin30": rm_projection_sin30,
        },
    }

    OUT_PATH.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
