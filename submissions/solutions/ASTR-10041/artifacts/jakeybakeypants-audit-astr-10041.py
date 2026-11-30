#!/usr/bin/env python3.12
"""Reproducible live API & EoR ionizing-budget / Gunn-Peterson saturation audit for ASTR-10041.

Zero external dependencies (Python 3.12 stdlib only).
Checks:
  1. Local repository verifier existence & catalog shard metadata (ASTR-10041, ASTR-10031, ASTR-10039).
  2. Live Crossref REST API metadata & citation counts for 5 canonical EoR / Planck / HERA papers.
  3. Deterministic IGM recombination time t_rec(z=7) across clumping C_HII = 1, 3, 10; Gunn-Peterson
     Ly-alpha optical depth saturation (~4e5 * x_HI at z=6); Planck tau_e = 0.054 instantaneous
     reionization redshift; and 21-cm absorption/emission brightness temperature swing.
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
OUT_PATH = Path(__file__).resolve().with_name("jakeybakeypants-audit-results-astr-10041.json")

USER_AGENT = "unsolved-science-spec-audit/1.0 (mailto:jakeybakeypants@users.noreply.github.com)"

CANONICAL_DOIS = [
    ("barkana_loeb_2001_first_sources", "10.1016/s0370-1573(01)00019-9"),
    ("fan_2006_quasar_eor", "10.1086/504836"),
    ("robertson_2015_planck_hst_eor", "10.1088/2041-8205/802/2/l19"),
    ("deboer_2017_hera", "10.1088/1538-3873/129/974/045001"),
    ("planck_2018_params", "10.1051/0004-6361/201833910"),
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
    by_id = {e["id"]: e for e in shard_entries if e.get("id") in {"ASTR-10031", "ASTR-10039", "ASTR-10041"}}

    a41 = by_id["ASTR-10041"]
    verifier_rel = a41["verification"]["verifier_repo"]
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

    # Planck 2018 cosmological baryon parameters
    n_h0_cm3 = 1.90e-7  # mean cosmic hydrogen density at z=0
    y_p = 0.2454
    x_p = 1.0 - y_p
    he_factor = 1.0 + y_p / (4.0 * x_p)  # singly-ionized He electron boost ~ 1.081
    alpha_b_1e4k = 2.59e-13  # cm^3/s Case B recombination at 10^4 K
    gyr_s = 1e9 * 365.25 * 86400.0

    z = 7.0
    n_h_z7 = n_h0_cm3 * ((1.0 + z) ** 3)
    rec_times_gyr = {}
    for c_hii in (1.0, 3.0, 10.0):
        t_rec_s = 1.0 / (c_hii * alpha_b_1e4k * he_factor * n_h_z7)
        rec_times_gyr[f"c_hii_{int(c_hii)}"] = round(t_rec_s / gyr_s, 3)

    # Gunn-Peterson Ly-alpha optical depth at z = 6: tau_GP ~ 4.0e5 * x_HI * ((1+z)/7)^(3/2)
    tau_gp_at_xhi_1e_4 = 4.0e5 * 1.0e-4  # = 40 -> e^-40 = 4.2e-18 (total black trough!)
    # Instantaneous Thomson optical depth check for z_re = 7.67 (Planck 2018: tau = 0.054):
    sigma_t_cm2 = 6.6524587e-25
    c_cm_s = 2.99792458e10
    h0_s = 67.4e5 / 3.08567758e24
    omega_m = 0.3153
    omega_l = 1.0 - omega_m
    # Integrate d(tau)/dz = c * n_e(z) * sigma_T / (H(z) * (1+z)) from 0 to 7.67
    n_steps = 1000
    dz = 7.67 / n_steps
    tau_e_calc = 0.0
    for i in range(n_steps):
        zi = (i + 0.5) * dz
        ez = math.sqrt(omega_m * ((1.0 + zi) ** 3) + omega_l)
        # Fully ionized H + HeI up to z=7.67, HeII below z=3.5
        f_he_e = 1.0 + (y_p / (2.0 * x_p) if zi < 3.5 else y_p / (4.0 * x_p))
        n_e = n_h0_cm3 * ((1.0 + zi) ** 3) * f_he_e
        tau_e_calc += dz * (c_cm_s * sigma_t_cm2 * n_e) / (h0_s * ez * (1.0 + zi))

    # 21-cm global signal at cosmic dawn (z = 17): T_cmb = 2.7255 * 18 = 49.06 K vs adiabatic T_K ~ 7 K
    t_cmb_z17 = 2.7255 * 18.0
    t_k_adiabatic_z17 = 7.0
    tb_absorption_mk = 27.0 * math.sqrt(18.0 / 10.0) * (1.0 - t_cmb_z17 / t_k_adiabatic_z17)
    tb_saturated_heating_mk = 27.0 * math.sqrt(18.0 / 10.0)  # T_S >> T_cmb

    results = {
        "problem_id": "ASTR-10041",
        "catalog_audit": {
            "title": a41["title"],
            "subfield": a41["subfield"],
            "verification_tier": a41["verification"]["tier"],
            "verification_adapter": a41["verification"]["adapter"],
            "verifier_repo": verifier_rel,
            "verifier_exists": verifier_exists,
            "coupled_entries": {
                "ASTR-10031": by_id["ASTR-10031"]["title"],
                "ASTR-10039": by_id["ASTR-10039"]["title"],
            },
        },
        "crossref_canonical_papers": crossref_papers,
        "eor_igm_calculations": {
            "z7_recombination_time_gyr_by_clumping": rec_times_gyr,
            "c_hii_10_to_1_photon_demand_ratio": 10.0,
            "gunn_peterson_tau_at_z6_xhi_1e_4": tau_gp_at_xhi_1e_4,
            "planck_instantaneous_z7_67_tau_e": round(tau_e_calc, 4),
            "z17_adiabatic_21cm_absorption_mk": round(tb_absorption_mk, 1),
            "z17_heated_21cm_emission_mk": round(tb_saturated_heating_mk, 1),
        },
    }

    OUT_PATH.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
