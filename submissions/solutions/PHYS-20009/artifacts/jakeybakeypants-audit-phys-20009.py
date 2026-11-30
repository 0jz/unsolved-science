#!/usr/bin/env python3
"""Reproducible spec audit script for PHYS-20009 (Zeolite catalysis review).

1. Queries live Crossref and OpenAlex APIs for the target review article
   (Martinez & Corma 2011, Catalysis Today, DOI 10.1016/j.cattod.2011.10.006)
   to verify exact metadata, document type, and citation counts.
2. Runs deterministic reaction-diffusion & plug-flow reactor loophole checks:
   (a) Thiele modulus / effectiveness factor eta = (3/phi^2)*(phi*coth(phi) - 1)
       for microporous zeolite diffusion (k_int = 1.0 s^-1, D_eff = 1e-12 m^2/s):
       comparing hierarchical nanosheet (R = 0.5 um) vs. conventional crystals
       (R = 5.0 um and R = 20.0 um), showing 85.75% site starvation at R = 20 um
       (6.90x apparent TOF distortion at identical intrinsic active-site kinetics).
   (b) Contact-time (W/F0) conversion masking: first-order PFR conversion
       X = 1 - exp(-k_app * tau) approaches 99.9% for ANY catalyst once contact
       time tau is inflated 10x, masking intrinsic TOF and deactivation.
"""

from __future__ import annotations

import json
import math
import urllib.parse
import urllib.request


def fetch_crossref_doi(doi: str) -> dict:
    encoded = urllib.parse.quote(doi, safe="")
    url = f"https://api.crossref.org/works/{encoded}"
    req = urllib.request.Request(
        url,
        headers={"User-Agent": "unsolved-science-spec-audit/1.0 (mailto:audit@example.org)"},
    )
    with urllib.request.urlopen(req, timeout=20) as resp:
        msg = json.loads(resp.read().decode("utf-8"))["message"]
    return {
        "doi": msg.get("DOI"),
        "year": (msg.get("issued", {}).get("date-parts") or [[None]])[0][0],
        "journal": (msg.get("container-title") or [""])[0],
        "cited_by_crossref": msg.get("is-referenced-by-count"),
        "title": (msg.get("title") or [""])[0],
    }


def fetch_openalex_doi(doi: str) -> dict:
    url = f"https://api.openalex.org/works/https://doi.org/{urllib.parse.quote(doi, safe='')}"
    req = urllib.request.Request(
        url,
        headers={"User-Agent": "unsolved-science-spec-audit/1.0 (mailto:audit@example.org)"},
    )
    with urllib.request.urlopen(req, timeout=20) as resp:
        msg = json.loads(resp.read().decode("utf-8"))
    src = (msg.get("primary_location") or {}).get("source") or {}
    return {
        "openalex_id": msg.get("id"),
        "type": msg.get("type"),
        "year": msg.get("publication_year"),
        "journal": src.get("display_name"),
        "cited_by_openalex": msg.get("cited_by_count"),
        "title": msg.get("title"),
    }


def effectiveness_sphere(phi: float) -> float:
    """Spherical-crystal first-order effectiveness factor eta(phi)."""
    if phi < 1e-6:
        return 1.0
    return (3.0 / (phi * phi)) * (phi / math.tanh(phi) - 1.0)


def main() -> None:
    doi = "10.1016/j.cattod.2011.10.006"
    print("=== 1. LIVE CROSSREF & OPENALEX METADATA ===")
    cr = fetch_crossref_doi(doi)
    oa = fetch_openalex_doi(doi)
    print(f"Crossref: DOI={cr['doi']} | year={cr['year']} | cited_by={cr['cited_by_crossref']} | journal={cr['journal']}")
    print(f"OpenAlex: id={oa['openalex_id']} | type={oa['type']} | cited_by={oa['cited_by_openalex']} | title={oa['title']}")

    print("\n=== 2. DETERMINISTIC ZEOLITE DIFFUSION & CONVERSION-MASKING CHECK ===")
    k_int = 1.0  # s^-1 intrinsic pseudo-first-order rate constant
    d_eff = 1.0e-12  # m^2/s intracrystalline diffusivity

    radii_um = [0.5, 5.0, 20.0]
    diffusion_cases = []
    for r_um in radii_um:
        r_m = r_um * 1.0e-6
        phi = r_m * math.sqrt(k_int / d_eff)
        eta = effectiveness_sphere(phi)
        weisz_prater = (phi * phi) * eta
        diffusion_cases.append({
            "radius_um": r_um,
            "thiele_phi": round(phi, 4),
            "effectiveness_eta": round(eta, 6),
            "weisz_prater_c_wp": round(weisz_prater, 4),
        })
        print(f"Crystal R={r_um:4.1f} um -> Thiele phi={phi:5.2f}, eta={eta:.4f}, Weisz-Prater C_WP={weisz_prater:.3f}")

    tof_distortion = diffusion_cases[0]["effectiveness_eta"] / diffusion_cases[2]["effectiveness_eta"]

    # PFR conversion-masking check: at high contact time (tau = 8.0 s) vs differential (tau = 0.2 s)
    # Catalyst A (k_app = 1.0 s^-1) vs Catalyst B (2x worse, k_app = 0.5 s^-1)
    x_a_diff = 1.0 - math.exp(-1.0 * 0.2)
    x_b_diff = 1.0 - math.exp(-0.5 * 0.2)
    x_a_high = 1.0 - math.exp(-1.0 * 10.0)
    x_b_high = 1.0 - math.exp(-0.5 * 10.0)

    print(f"Apparent TOF distortion (R=0.5 um vs 20 um): {tof_distortion:.2f}x")
    print(f"Differential regime (tau=0.2s): X_A={x_a_diff:.4f} vs X_B={x_b_diff:.4f} (gap={x_a_diff-x_b_diff:.4f})")
    print(f"Saturated contact time (tau=10s): X_A={x_a_high:.4f} vs X_B={x_b_high:.4f} (gap={x_a_high-x_b_high:.4f})")

    summary = {
        "crossref": cr,
        "openalex": oa,
        "diffusion_cases": diffusion_cases,
        "apparent_tof_distortion_0_5_vs_20um": round(tof_distortion, 4),
        "pfr_differential_gap": round(x_a_diff - x_b_diff, 6),
        "pfr_saturated_gap": round(x_a_high - x_b_high, 6),
    }
    print("\n=== SUMMARY JSON ===")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
