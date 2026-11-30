#!/usr/bin/env python3.12
"""Reproducible live API & AGN-feedback energy-coupling audit for ASTR-10046.

Zero external dependencies (Python 3.12 stdlib only).
Checks:
  1. Local repository verifier existence & catalog shard metadata (ASTR-10046, ASTR-10044, ASTR-10045, ASTR-10035).
  2. Live Crossref REST API metadata & citation counts for 5 canonical SMBH-host coevolution,
     AGN feedback, and cosmic star-formation history papers.
  3. Deterministic comparison of SMBH radiated energy (eps_r = 0.10) vs bulge binding energy
     (~1,100x surplus for M_bulge = 10^11 M_sun, sigma = 200 km/s), radial scale dynamic range
     (R_e / r_g ~ 10^8), and local vs JWST high-z M_BH/M_* offset.
"""

from __future__ import annotations

import json
import time
import urllib.error
import urllib.request
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[4]
SHARD_PATH = REPO_ROOT / "web" / "data" / "shards" / "physical-sciences.json"
OUT_PATH = Path(__file__).resolve().with_name("jakeybakeypants-audit-results-astr-10046.json")

USER_AGENT = "unsolved-science-spec-audit/1.0 (mailto:jakeybakeypants@users.noreply.github.com)"

CANONICAL_DOIS = [
    ("springel_2005_bh_mergers", "10.1111/j.1365-2966.2005.09238.x"),
    ("croton_2006_agn_lives", "10.1111/j.1365-2966.2005.09675.x"),
    ("fabian_2012_agn_feedback", "10.1146/annurev-astro-081811-125521"),
    ("kormendy_ho_2013_coevolution", "10.1146/annurev-astro-082708-101811"),
    ("madau_dickinson_2014_sfrd", "10.1146/annurev-astro-081811-125615"),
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
    related = {"ASTR-10035", "ASTR-10044", "ASTR-10045", "ASTR-10046"}
    by_id = {e["id"]: e for e in shard_entries if e.get("id") in related}

    a46 = by_id["ASTR-10046"]
    verifier_rel = a46["verification"]["verifier_repo"]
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

    # Canonical L* classical bulge: M_bulge = 10^11 M_sun, sigma = 200 km/s, R_e = 5 kpc
    # Kormendy & Ho (2013): M_BH / M_bulge = 0.0049 at 10^11 M_sun -> M_BH = 4.9e8 M_sun
    m_sun_g = 1.98847e33
    c_cgs = 2.99792458e10
    g_cgs = 6.67430e-8
    pc_cm = 3.08567758e18

    m_bulge_msun = 1.0e11
    m_bh_msun = 0.0049 * m_bulge_msun
    sigma_cm_s = 200.0e5
    eps_r = 0.10

    e_bind_erg = (m_bulge_msun * m_sun_g) * (sigma_cm_s ** 2)
    e_rad_bh_erg = eps_r * (m_bh_msun * m_sun_g) * (c_cgs ** 2)
    rad_to_bind_ratio = e_rad_bh_erg / e_bind_erg
    required_coupling_eff_pct = 100.0 / rad_to_bind_ratio

    # Dynamic scale gap: R_e = 5 kpc vs r_g = G M_BH / c^2
    r_e_cm = 5000.0 * pc_cm
    r_g_cm = g_cgs * (m_bh_msun * m_sun_g) / (c_cgs ** 2)
    scale_ratio_re_to_rg = r_e_cm / r_g_cm

    # Local vs high-z JWST M_BH / M_* offset (0.0049 vs 0.05)
    highz_to_local_bh_star_ratio = 0.05 / 0.0049

    results = {
        "problem_id": "ASTR-10046",
        "catalog_audit": {
            "title": a46["title"],
            "subfield": a46["subfield"],
            "verification_tier": a46["verification"]["tier"],
            "verification_adapter": a46["verification"]["adapter"],
            "verifier_repo": verifier_rel,
            "verifier_exists": verifier_exists,
            "overlapping_entries": {
                pid: by_id[pid]["title"] for pid in ("ASTR-10035", "ASTR-10044", "ASTR-10045")
            },
        },
        "crossref_canonical_papers": crossref_papers,
        "coevolution_calculations": {
            "m_bulge_msun": m_bulge_msun,
            "kormendy_ho_m_bh_msun": m_bh_msun,
            "bulge_binding_energy_erg": float(f"{e_bind_erg:.3e}"),
            "bh_radiated_energy_eps0_1_erg": float(f"{e_rad_bh_erg:.3e}"),
            "e_rad_to_e_bind_ratio": round(rad_to_bind_ratio, 1),
            "min_coupling_for_e_bind_pct": round(required_coupling_eff_pct, 4),
            "r_e_5kpc_to_r_g_scale_ratio": float(f"{scale_ratio_re_to_rg:.3e}"),
            "jwst_0_05_to_local_0_0049_ratio": round(highz_to_local_bh_star_ratio, 1),
        },
    }

    OUT_PATH.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
