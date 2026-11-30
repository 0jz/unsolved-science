#!/usr/bin/env python3.12
"""Reproducible live API & black-hole interior / echo-delay audit for ASTR-10043.

Zero external dependencies (Python 3.12 stdlib only).
Checks:
  1. Local repository verifier existence & catalog shard metadata (ASTR-10043, ASTR-10042, ASTR-10049, ASTR-10051, ASTR-10052).
  2. Live Crossref REST API metadata & citation counts for 5 canonical singularity, Hawking,
     Poisson-Israel mass-inflation, LIGO GW150914, and GW ringdown-echo papers.
  3. Deterministic Kerr outer/inner Cauchy-horizon radii, inner surface gravity kappa_-,
     mass-inflation Planck e-folding time, and ECO Planck-scale GW echo delay (111-222 ms vs
     ~4 ms ringdown damping time) for a GW150914-like 62 M_sun, a_* = 0.68 remnant.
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
OUT_PATH = Path(__file__).resolve().with_name("jakeybakeypants-audit-results-astr-10043.json")

USER_AGENT = "unsolved-science-spec-audit/1.0 (mailto:jakeybakeypants@users.noreply.github.com)"

CANONICAL_DOIS = [
    ("penrose_1965_singularities", "10.1103/physrevlett.14.57"),
    ("hawking_1975_particle_creation", "10.1007/bf02345020"),
    ("poisson_israel_1990_mass_inflation", "10.1103/PhysRevD.41.1796"),
    ("ligo_2016_gw150914", "10.1103/physrevlett.116.061102"),
    ("cardoso_2016_ringdown_horizon_probe", "10.1103/PhysRevLett.116.171101"),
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
    related_ids = {"ASTR-10042", "ASTR-10043", "ASTR-10049", "ASTR-10051", "ASTR-10052"}
    by_id = {e["id"]: e for e in shard_entries if e.get("id") in related_ids}

    a43 = by_id["ASTR-10043"]
    verifier_rel = a43["verification"]["verifier_repo"]
    verifier_exists = (REPO_ROOT / verifier_rel).exists()

    crossref_papers: dict[str, dict] = {}
    for key, doi in CANONICAL_DOIS:
        msg = fetch_json(f"https://api.crossref.org/works/{doi}")["message"]
        crossref_papers[key] = {
            "doi": doi,
            "title": (msg.get("title") or [""])[0],
            "crossref_citations": msg.get("is-referenced-by-count"),
            "container": (msg.get("container-title") or [""])[0],
        }
        time.sleep(0.25)

    # GW150914-like remnant: M = 62 M_sun, dimensionless spin a_* = 0.68
    g_si = 6.67430e-11
    m_sun_kg = 1.98847e30
    c_si = 2.99792458e8
    l_planck_m = 1.616255e-35

    m_bh = 62.0
    a_star = 0.68
    r_g_m = g_si * (m_bh * m_sun_kg) / (c_si ** 2)
    t_g_s = r_g_m / c_si

    # Kerr event horizon r_+ and inner Cauchy horizon r_-
    sqrt_term = math.sqrt(1.0 - a_star ** 2)
    r_plus_rg = 1.0 + sqrt_term
    r_minus_rg = 1.0 - sqrt_term
    r_plus_m = r_plus_rg * r_g_m

    # Kerr inner Cauchy-horizon surface gravity kappa_- (in units of c^2/(GM) -> c/r_g for rate in s^-1)
    kappa_minus_dimless = (r_plus_rg - r_minus_rg) / (2.0 * (r_minus_rg ** 2 + a_star ** 2))
    tau_mass_inflation_ms = (t_g_s / kappa_minus_dimless) * 1000.0

    # GW echo delay time Delta_t_echo ~ 4 * t_g * ln(1 / eps) for Planck-scale reflector outside horizon
    eps_coord_lp = l_planck_m / r_plus_m
    eps_proper_lp = (l_planck_m / r_plus_m) ** 2
    dt_echo_coord_lp_ms = (4.0 * t_g_s * abs(math.log(eps_coord_lp))) * 1000.0
    dt_echo_proper_lp_ms = (4.0 * t_g_s * abs(math.log(eps_proper_lp))) * 1000.0

    # Typical fundamental l=m=2 QNM ringdown damping time ~ 4 ms for 62 M_sun, a_*=0.68
    tau_qnm_ms = 4.0

    results = {
        "problem_id": "ASTR-10043",
        "catalog_audit": {
            "title": a43["title"],
            "statement": a43["statement"],
            "subfield": a43["subfield"],
            "verification_tier": a43["verification"]["tier"],
            "verification_adapter": a43["verification"]["adapter"],
            "verifier_repo": verifier_rel,
            "verifier_exists": verifier_exists,
            "overlapping_entries": {
                pid: by_id[pid]["title"] for pid in ("ASTR-10042", "ASTR-10049", "ASTR-10051", "ASTR-10052")
            },
        },
        "crossref_canonical_papers": crossref_papers,
        "bh_interior_calculations": {
            "remnant_mass_msun": m_bh,
            "kerr_spin_a_star": a_star,
            "r_g_km": round(r_g_m / 1000.0, 2),
            "r_plus_in_rg": round(r_plus_rg, 4),
            "r_cauchy_minus_in_rg": round(r_minus_rg, 4),
            "mass_inflation_efold_ms": round(tau_mass_inflation_ms, 3),
            "planck_coord_eps": float(f"{eps_coord_lp:.3e}"),
            "gw_echo_delay_coord_lp_ms": round(dt_echo_coord_lp_ms, 1),
            "gw_echo_delay_proper_lp_ms": round(dt_echo_proper_lp_ms, 1),
            "echo_delay_to_4ms_ringdown_ratio": round(dt_echo_proper_lp_ms / tau_qnm_ms, 1),
        },
    }

    OUT_PATH.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
