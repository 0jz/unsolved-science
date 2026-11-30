#!/usr/bin/env python3.12
"""Reproducible live API & Eddington-Salpeter SMBH-seed growth audit for ASTR-10045.

Zero external dependencies (Python 3.12 stdlib only).
Checks:
  1. Local repository verifier existence & catalog shard metadata (ASTR-10045..10048, ASTR-10039).
  2. Live Crossref REST API metadata & citation counts for 5 canonical SMBH-seed, direct-collapse,
     z=7.54 quasar, and z~10 UHZ1 X-ray quasar papers.
  3. Deterministic Salpeter timescale (450.5 Myr), e-folding time vs radiative efficiency epsilon_r,
     and required e-folding times for light (100 M_sun) vs heavy DCBH (10^5 M_sun) seeds to reach
     ULAS J1342+0928 (8e8 M_sun at z=7.54) and UHZ1 (4e7 M_sun at z=10.1).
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
OUT_PATH = Path(__file__).resolve().with_name("jakeybakeypants-audit-results-astr-10045.json")

USER_AGENT = "unsolved-science-spec-audit/1.0 (mailto:jakeybakeypants@users.noreply.github.com)"

CANONICAL_DOIS = [
    ("begelman_2006_dcbh_quasistars", "10.1111/j.1365-2966.2006.10467.x"),
    ("banados_2018_z7_54_quasar", "10.1038/nature25180"),
    ("dave_2019_simba_bh", "10.1093/mnras/stz937"),
    ("inayoshi_2020_smbh_assembly", "10.1146/annurev-astro-120419-014455"),
    ("bogdan_2024_uhz1_heavy_seed", "10.1038/s41550-023-02111-9"),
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


def cosmic_age_gyr(z: float, h0: float = 67.4, omega_m: float = 0.3153) -> float:
    """Flat Lambda-CDM age of Universe t(z) in Gyr via midpoint integration."""
    h0_s = (h0 * 1e5) / 3.08567758e24
    gyr_s = 1e9 * 365.25 * 86400.0
    omega_l = 1.0 - omega_m
    n = 2000
    a_max = 1.0 / (1.0 + z)
    da = a_max / n
    t_s = 0.0
    for i in range(n):
        a = (i + 0.5) * da
        h_a = h0_s * math.sqrt(omega_m / (a ** 3) + omega_l)
        t_s += da / (a * h_a)
    return t_s / gyr_s


def main() -> None:
    shard_entries = json.loads(SHARD_PATH.read_text(encoding="utf-8"))
    related = {"ASTR-10039", "ASTR-10045", "ASTR-10046", "ASTR-10047", "ASTR-10048"}
    by_id = {e["id"]: e for e in shard_entries if e.get("id") in related}

    a45 = by_id["ASTR-10045"]
    verifier_rel = a45["verification"]["verifier_repo"]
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

    # Salpeter time t_salp0 = sigma_T * c / (4 * pi * G * m_p)
    sigma_t = 6.6524587e-29  # m^2
    c_si = 2.99792458e8
    g_si = 6.67430e-11
    m_p_kg = 1.6726219e-27
    myr_s = 1e6 * 365.25 * 86400.0
    t_salp0_myr = (sigma_t * c_si / (4.0 * math.pi * g_si * m_p_kg)) / myr_s

    def efold_myr(eps_r: float) -> float:
        return t_salp0_myr * (eps_r / (1.0 - eps_r))

    t_e_010 = efold_myr(0.10)
    t_e_005 = efold_myr(0.05)
    t_e_042 = efold_myr(0.42)  # Thorne maximal Kerr disk

    t_z20_myr = cosmic_age_gyr(20.0) * 1000.0
    t_z15_myr = cosmic_age_gyr(15.0) * 1000.0
    t_z10_1_myr = cosmic_age_gyr(10.1) * 1000.0
    t_z7_54_myr = cosmic_age_gyr(7.54) * 1000.0

    # Light (100 M_sun) vs Heavy DCBH (10^5 M_sun) to ULAS J1342 (8e8 M_sun, z=7.54) & UHZ1 (4e7 M_sun, z=10.1)
    n_efold_light_j1342 = math.log(8.0e8 / 100.0)
    n_efold_heavy_j1342 = math.log(8.0e8 / 1.0e5)
    n_efold_light_uhz1 = math.log(4.0e7 / 100.0)
    n_efold_heavy_uhz1 = math.log(4.0e7 / 1.0e5)

    results = {
        "problem_id": "ASTR-10045",
        "catalog_audit": {
            "title": a45["title"],
            "subfield": a45["subfield"],
            "verification_tier": a45["verification"]["tier"],
            "verification_adapter": a45["verification"]["adapter"],
            "verifier_repo": verifier_rel,
            "verifier_exists": verifier_exists,
            "compound_two_part_question": True,
            "overlapping_entries": {
                pid: by_id[pid]["title"] for pid in ("ASTR-10039", "ASTR-10046", "ASTR-10047", "ASTR-10048")
            },
        },
        "crossref_canonical_papers": crossref_papers,
        "smbh_growth_calculations": {
            "salpeter_time_t0_myr": round(t_salp0_myr, 2),
            "efolding_time_eps0_05_myr": round(t_e_005, 2),
            "efolding_time_eps0_10_myr": round(t_e_010, 2),
            "efolding_time_kerr_max_eps0_42_myr": round(t_e_042, 2),
            "cosmic_age_z20_myr": round(t_z20_myr, 1),
            "cosmic_age_z15_myr": round(t_z15_myr, 1),
            "cosmic_age_z10_1_uhz1_myr": round(t_z10_1_myr, 1),
            "cosmic_age_z7_54_j1342_myr": round(t_z7_54_myr, 1),
            "j1342_light_100msun_eps0_10_req_myr": round(n_efold_light_j1342 * t_e_010, 1),
            "j1342_available_from_z20_myr": round(t_z7_54_myr - t_z20_myr, 1),
            "j1342_heavy_1e5msun_eps0_10_req_myr": round(n_efold_heavy_j1342 * t_e_010, 1),
            "uhz1_light_100msun_eps0_10_req_myr": round(n_efold_light_uhz1 * t_e_010, 1),
            "uhz1_heavy_1e5msun_eps0_10_req_myr": round(n_efold_heavy_uhz1 * t_e_010, 1),
        },
    }

    OUT_PATH.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
