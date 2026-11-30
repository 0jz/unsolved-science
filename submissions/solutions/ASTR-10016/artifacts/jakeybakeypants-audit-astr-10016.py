#!/usr/bin/env python3.12
"""Reproducible live API & coronal-heating dissipation-scale audit for ASTR-10016.

Zero external dependencies (Python 3.12 stdlib only).
Checks:
  1. Local repository verifier existence & catalog shard metadata (ASTR-10016, ASTR-10017).
  2. Live NOAA SWPC GOES primary solar X-ray flux (0.1-0.8 nm, 6-hour window) converted to
     equivalent coronal radiative luminosity at 1 AU.
  3. Live Crossref REST API metadata & citation counts for 5 canonical coronal-heating papers.
  4. Deterministic Spitzer resistivity, magnetic Reynolds number R_m, Alfvén speed, Poynting braiding
     flux, and ion-inertial dissipation scale d_i across Quiet Sun (10 G) and Active Region (100 G).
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
OUT_PATH = Path(__file__).resolve().with_name("jakeybakeypants-audit-results-astr-10016.json")

USER_AGENT = "unsolved-science-spec-audit/1.0 (mailto:jakeybakeypants@users.noreply.github.com)"

CANONICAL_DOIS = [
    ("withbroe_noyes_1977_energy_flow", "10.1146/annurev.aa.15.090177.002051"),
    ("parker_1988_nanoflares", "10.1086/166485"),
    ("klimchuk_2006_coronal_heating", "10.1007/s11207-006-0055-z"),
    ("de_pontieu_2007_alfvenic_waves", "10.1126/science.1151747"),
    ("cranmer_winebarger_2019_corona", "10.1146/annurev-astro-091918-104416"),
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
    by_id = {e["id"]: e for e in shard_entries if e.get("id") in {"ASTR-10016", "ASTR-10017"}}

    a16 = by_id["ASTR-10016"]
    verifier_rel = a16["verification"]["verifier_repo"]
    verifier_exists = (REPO_ROOT / verifier_rel).exists()

    # Live NOAA SWPC GOES primary solar X-ray flux (0.1-0.8 nm)
    goes_rows = fetch_json("https://services.swpc.noaa.gov/json/goes/primary/xrays-6-hour.json")
    long_band = [r for r in goes_rows if r.get("energy") == "0.1-0.8nm" and r.get("flux") is not None]
    latest_goes = long_band[-1]
    mean_flux_w_m2 = sum(float(r["flux"]) for r in long_band) / len(long_band)

    au_m = 1.4959787e11
    r_sun_m = 6.957e8
    solar_surface_area_m2 = 4.0 * math.pi * (r_sun_m ** 2)
    xray_lum_w = mean_flux_w_m2 * 4.0 * math.pi * (au_m ** 2)
    mean_xray_surface_flux_w_m2 = xray_lum_w / solar_surface_area_m2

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

    # Deterministic coronal plasma & resistive-scale calculations
    mu0 = 4.0 * math.pi * 1e-7
    m_p = 1.6726219e-27
    n_e_m3 = 1.0e15
    t_cor_k = 1.5e6
    t_phot_k = 5778.0
    l_loop_m = 1.0e8  # 100 Mm coronal loop
    v_foot_m_s = 1000.0  # 1 km/s photospheric granulation footpoint velocity
    tan_theta = 0.25  # Parker braiding shear angle

    # Spitzer magnetic diffusivity eta (m^2/s): ~ 1e9 * T^(-3/2)
    eta_spitzer = 1.0e9 * (t_cor_k ** -1.5)
    tau_diff_yr = (l_loop_m ** 2) / eta_spitzer / (365.25 * 86400.0)
    # Proton ion-inertial length d_i = c / omega_pi (m)
    c_m_s = 2.99792458e8
    eps0 = 8.8541878e-12
    q_e = 1.6021766e-19
    omega_pi = math.sqrt(n_e_m3 * (q_e ** 2) / (eps0 * m_p))
    d_i_m = c_m_s / omega_pi

    regimes = {}
    for label, b_gauss in [("quiet_sun_10G", 10.0), ("active_region_100G", 100.0)]:
        b_tesla = b_gauss * 1e-4
        v_a_km_s = (b_tesla / math.sqrt(mu0 * n_e_m3 * m_p)) / 1000.0
        r_m = (v_a_km_s * 1000.0) * l_loop_m / eta_spitzer
        poynting_flux_w_m2 = ((b_tesla ** 2) / mu0) * v_foot_m_s * tan_theta
        regimes[label] = {
            "b_gauss": b_gauss,
            "alfven_speed_km_s": round(v_a_km_s, 1),
            "magnetic_reynolds_number": float(f"{r_m:.3e}"),
            "parker_poynting_flux_w_m2": round(poynting_flux_w_m2, 1),
        }

    results = {
        "problem_id": "ASTR-10016",
        "catalog_audit": {
            "title": a16["title"],
            "subfield": a16["subfield"],
            "verification_tier": a16["verification"]["tier"],
            "verification_adapter": a16["verification"]["adapter"],
            "verifier_repo": verifier_rel,
            "verifier_exists": verifier_exists,
            "neighbor_astr_10017_title": by_id["ASTR-10017"]["title"],
        },
        "noaa_swpc_goes_xray_live": {
            "satellite": latest_goes.get("satellite"),
            "latest_time_tag": latest_goes.get("time_tag"),
            "n_samples_6hr": len(long_band),
            "mean_0_1_0_8nm_flux_w_m2": float(f"{mean_flux_w_m2:.3e}"),
            "implied_solar_0_1_0_8nm_surface_flux_w_m2": round(mean_xray_surface_flux_w_m2, 2),
        },
        "crossref_canonical_papers": crossref_papers,
        "coronal_heating_calculations": {
            "photosphere_k": t_phot_k,
            "corona_k": t_cor_k,
            "corona_to_photosphere_temp_ratio": round(t_cor_k / t_phot_k, 1),
            "spitzer_eta_m2_s": round(eta_spitzer, 4),
            "macroscopic_100mm_diffusion_time_yr": float(f"{tau_diff_yr:.3e}"),
            "ion_inertial_length_d_i_m": round(d_i_m, 2),
            "loop_to_ion_inertial_scale_ratio": float(f"{(l_loop_m / d_i_m):.3e}"),
            "regimes": regimes,
        },
    }

    OUT_PATH.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
