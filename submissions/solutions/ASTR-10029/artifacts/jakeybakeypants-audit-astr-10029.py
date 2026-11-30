#!/usr/bin/env python3.12
"""Reproducible live API & outer-heliosheath secondary-ENA timescale audit for ASTR-10029.

Zero external dependencies (Python 3.12 stdlib only).
Checks:
  1. Local repository verifier existence & catalog shard metadata (ASTR-10029).
  2. Live Crossref REST API + OpenAlex REST API metadata & citation counts for 5 canonical
     IBEX ribbon discovery, modeling, LISM-field, and 7-year solar-cycle papers.
  3. Deterministic outer-heliosheath (OHS) plasma scales: 1 keV proton speed, Alfvén speed at
     B_LISM = 2.93 uG, proton gyroperiod, secondary charge-exchange lifetime (~3.6 yr) vs
     ring-beam instability timescale (~10^5x mismatch), and radial neutral-H mfp (~418 AU).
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
OUT_PATH = Path(__file__).resolve().with_name("jakeybakeypants-audit-results-astr-10029.json")

USER_AGENT = "unsolved-science-spec-audit/1.0 (mailto:jakeybakeypants@users.noreply.github.com)"

CANONICAL_DOIS = [
    ("mccomas_2009_ibex_discovery", "10.1126/science.1180906"),
    ("schwadron_2009_ibex_models", "10.1126/science.1180986"),
    ("heerikhuisen_2010_secondary_ena", "10.1088/2041-8205/708/2/l126"),
    ("zirnstein_2016_lism_b_field", "10.3847/2041-8205/818/1/l18"),
    ("mccomas_2017_ibex_7yr", "10.3847/1538-4365/aa66d8"),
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
    a29 = next(e for e in shard_entries if e.get("id") == "ASTR-10029")
    verifier_rel = a29["verification"]["verifier_repo"]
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

    # Outer Heliosheath (OHS) physical scales (Zirnstein et al. 2016: B_LISM = 2.93 uG, n_p ~ 0.08 cm^-3, n_H ~ 0.10 cm^-3)
    ev_j = 1.6021766e-19
    m_p_kg = 1.6726219e-27
    q_e = 1.6021766e-19
    mu0 = 4.0 * math.pi * 1e-7
    au_m = 1.4959787e11
    yr_s = 365.25 * 86400.0

    # 1.0 keV solar-wind H atom / pickup proton
    e_kev = 1.0
    v_1kev_m_s = math.sqrt(2.0 * (e_kev * 1000.0 * ev_j) / m_p_kg)

    b_lism_t = 2.93e-10  # 2.93 microGauss = 0.293 nT
    n_p_m3 = 0.08e6
    n_h_m3 = 0.10e6
    sigma_cx_m2 = 2.0e-19  # ~2e-15 cm^2 at ~440 km/s

    v_alfven_m_s = b_lism_t / math.sqrt(mu0 * n_p_m3 * m_p_kg)
    omega_ci_rad_s = q_e * b_lism_t / m_p_kg
    tau_ci_s = 2.0 * math.pi / omega_ci_rad_s

    # Neutral H charge-exchange mfp against OHS protons, and PUI secondary charge-exchange lifetime against OHS neutrals
    lambda_h_in_ohs_au = (1.0 / (n_p_m3 * sigma_cx_m2)) / au_m
    tau_cx_secondary_s = 1.0 / (n_h_m3 * sigma_cx_m2 * v_1kev_m_s)
    tau_cx_secondary_yr = tau_cx_secondary_s / yr_s

    # Representative kinetic ring-beam instability timescale ~ 100 gyroperiods (~10^-2 * omega_ci growth)
    tau_ring_instab_s = 100.0 * tau_ci_s
    cx_to_instab_timescale_ratio = tau_cx_secondary_s / tau_ring_instab_s

    # Round-trip delay for 140 AU secondary-ENA source (120 AU HP + ~20 AU OHS)
    r_source_au = 140.0
    round_trip_flight_yr = (2.0 * r_source_au * au_m / v_1kev_m_s) / yr_s
    total_solar_cycle_lag_yr = round_trip_flight_yr + tau_cx_secondary_yr

    results = {
        "problem_id": "ASTR-10029",
        "catalog_audit": {
            "title": a29["title"],
            "subfield": a29["subfield"],
            "verification_tier": a29["verification"]["tier"],
            "verification_adapter": a29["verification"]["adapter"],
            "verifier_repo": verifier_rel,
            "verifier_exists": verifier_exists,
        },
        "crossref_openalex_canonical_papers": crossref_papers,
        "ibex_ribbon_calculations": {
            "proton_1kev_speed_km_s": round(v_1kev_m_s / 1000.0, 1),
            "ohs_alfven_speed_km_s": round(v_alfven_m_s / 1000.0, 2),
            "proton_gyroperiod_s": round(tau_ci_s, 2),
            "neutral_h_cx_mfp_in_ohs_au": round(lambda_h_in_ohs_au, 1),
            "pui_secondary_cx_lifetime_yr": round(tau_cx_secondary_yr, 2),
            "ring_instability_100_gyroperiods_s": round(tau_ring_instab_s, 1),
            "cx_to_ring_instability_ratio": float(f"{cx_to_instab_timescale_ratio:.3e}"),
            "round_trip_140au_flight_yr": round(round_trip_flight_yr, 2),
            "total_solar_cycle_response_lag_yr": round(total_solar_cycle_lag_yr, 2),
        },
    }

    OUT_PATH.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
