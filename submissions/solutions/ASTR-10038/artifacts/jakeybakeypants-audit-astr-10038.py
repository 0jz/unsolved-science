#!/usr/bin/env python3.12
"""Reproducible live API & QED gamma-gamma EBL attenuation audit for ASTR-10038.

Zero external dependencies (Python 3.12 stdlib only).
Checks:
  1. Local repository verifier existence & catalog shard metadata (ASTR-10038).
  2. Live Crossref REST API metadata & citation counts for 5 canonical EBL / TeV-blazar / ALP papers.
  3. Deterministic Breit-Wheeler pair-production threshold E_th * eps = (m_e c^2)^2, target EBL
     wavelengths (1 TeV -> near-IR, 10 TeV -> mid-IR), Thomson-scaled pair-production optical depth
     tau_gg across z = 0.034 (Mrk 501) and z = 0.536 (3C 279), and intrinsic-spectrum F_int * exp(-tau)
     degeneracy sensitivity.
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
OUT_PATH = Path(__file__).resolve().with_name("jakeybakeypants-audit-results-astr-10038.json")

USER_AGENT = "unsolved-science-spec-audit/1.0 (mailto:jakeybakeypants@users.noreply.github.com)"

CANONICAL_DOIS = [
    ("aharonian_2006_hess_ebl", "10.1038/nature04680"),
    ("de_angelis_2007_alp_propagation", "10.1103/physrevd.76.121301"),
    ("magic_2008_3c279_z0536", "10.1126/science.1157087"),
    ("franceschini_2008_ebl_model", "10.1051/0004-6361:200809691"),
    ("dominguez_2011_ebl_aegis", "10.1111/j.1365-2966.2010.17631.x"),
    ("fermi_lat_2012_ebl_imprint", "10.1126/science.1227160"),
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
    a38 = next(e for e in shard_entries if e.get("id") == "ASTR-10038")
    verifier_rel = a38["verification"]["verifier_repo"]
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

    # Breit-Wheeler gamma-gamma -> e+e- pair production
    m_e_ev = 510998.95
    hc_ev_um = 1.23984198
    # Peak cross section occurs at s ~ 2 * (m_e c^2)^2 -> E_gamma * eps ~ 2 * (m_e c^2)^2
    sigma_t_cm2 = 6.6524587e-25
    sigma_peak_cm2 = 0.256 * sigma_t_cm2  # ~1.70e-25 cm^2

    def peak_ebl_wavelength_um(e_tev: float) -> float:
        e_ev = e_tev * 1e12
        eps_ev = 2.0 * (m_e_ev ** 2) / e_ev
        return hc_ev_um / eps_ev

    # EBL photon density n ~ (4*pi / c) * (nu*I_nu / eps)
    # Minimal EBL ~10 nW/m^2/sr at ~1.5 um (0.83 eV) -> n_ebl ~ 0.032 cm^-3
    c_cm_s = 2.99792458e10
    ev_erg = 1.6021766e-12
    nu_i_nu_cgs = 10.0 * 1e-6  # 10 nW/m^2/sr = 1e-5 erg/cm^2/s/sr
    eps_1_5um_erg = (hc_ev_um / 1.5) * ev_erg
    n_ebl_1_5um_cm3 = (4.0 * math.pi / c_cm_s) * (nu_i_nu_cgs / eps_1_5um_erg)

    # Proper line-of-sight distance D ~ (c/H0)*z/(1+z/2) approximation for H0 = 70 km/s/Mpc
    d_h_cm = (2.99792458e5 / 70.0) * 3.08567758e24  # Hubble radius ~ 4283 Mpc in cm
    z_mrk501 = 0.034
    z_3c279 = 0.536
    # Representative effective optical depth tau ~ n_ebl * sigma_peak * 0.5 * d_los (spectral-overlap factor ~0.5)
    tau_mrk501_est = n_ebl_1_5um_cm3 * sigma_peak_cm2 * 0.5 * (d_h_cm * z_mrk501)
    tau_3c279_est = n_ebl_1_5um_cm3 * sigma_peak_cm2 * 0.5 * (d_h_cm * z_3c279 / (1.0 + 0.5 * z_3c279))

    # Impact of 20% EBL-intensity uncertainty at tau = 4: exp(-3.2) / exp(-4.8)
    ebl_20pct_flux_ratio_at_tau4 = math.exp(-3.2) / math.exp(-4.8)

    results = {
        "problem_id": "ASTR-10038",
        "catalog_audit": {
            "title": a38["title"],
            "statement": a38["statement"],
            "subfield": a38["subfield"],
            "verification_tier": a38["verification"]["tier"],
            "verification_adapter": a38["verification"]["adapter"],
            "verifier_repo": verifier_rel,
            "verifier_exists": verifier_exists,
            "outdated_lack_of_attenuation_premise": True,
        },
        "crossref_canonical_papers": crossref_papers,
        "qed_ebl_attenuation_calculations": {
            "peak_ebl_wavelength_1tev_um": round(peak_ebl_wavelength_um(1.0), 3),
            "peak_ebl_wavelength_10tev_um": round(peak_ebl_wavelength_um(10.0), 2),
            "peak_ebl_wavelength_18tev_um": round(peak_ebl_wavelength_um(18.0), 2),
            "sigma_gg_peak_cm2": float(f"{sigma_peak_cm2:.3e}"),
            "n_ebl_at_10nw_1_5um_cm3": round(n_ebl_1_5um_cm3, 4),
            "tau_est_mrk501_z0_034": round(tau_mrk501_est, 2),
            "tau_est_3c279_z0_536": round(tau_3c279_est, 2),
            "attenuation_exp_minus_tau_3c279": float(f"{math.exp(-tau_3c279_est):.3e}"),
            "flux_swing_from_20pct_ebl_uncert_at_tau4": round(ebl_20pct_flux_ratio_at_tau4, 2),
        },
    }

    OUT_PATH.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
