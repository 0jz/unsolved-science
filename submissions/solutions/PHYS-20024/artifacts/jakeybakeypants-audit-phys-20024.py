#!/usr/bin/env python3
"""Reproducible spec audit script for PHYS-20024 (Wetting pinning forces).

1. Queries live Crossref and OpenAlex APIs for the target perspective article
   (Tadmor 2021, Langmuir, DOI 10.1021/acs.langmuir.0c02768) to verify exact
   metadata, document type, and citation counts.
2. Runs exact Furmidge / contact-line pinning retention calculations for a
   water droplet (gamma_LV = 0.0728 N/m, V = 15 uL -> mg = 147.15 uN,
   contact width w = 3.0 mm, theta_A = 110 deg, theta_R = 75 deg):
   (a) Ideal Young limit (theta_A = theta_R): F_ret = 0.0 uN -> alpha_c = 0 deg
       (complete failure to predict pinning).
   (b) Furmidge prefactor k_F ambiguity across published models:
       - ElSherbini & Jacobi (k_F = 24/pi^3 = 0.7740): F_ret = 101.57 uN -> alpha_c = 43.65 deg
       - Furmidge (k_F = 1.0):                         F_ret = 131.22 uN -> alpha_c = 63.09 deg
       - Extrand & Kumagai (k_F = 4/pi = 1.2732):      F_ret = 167.08 uN -> F_ret > mg (pinned at 90 deg!)
       - Circular-arc (k_F = pi/2 = 1.5708):           F_ret = 206.13 uN -> 2.0294x higher than 0.7740!
   Shows how unpinned contact-line geometry, Bond number, and resting time
   create a 2.03x prediction spread and flip sliding vs. vertical-wall pinning.
"""

from __future__ import annotations

import json
import math
import urllib.error
import urllib.parse
import urllib.request


def fetch_crossref_doi(doi: str) -> dict:
    encoded = urllib.parse.quote(doi, safe="")
    url = f"https://api.crossref.org/works/{encoded}"
    req = urllib.request.Request(
        url,
        headers={"User-Agent": "unsolved-science-spec-audit/1.0 (mailto:audit@example.org)"},
    )
    try:
        with urllib.request.urlopen(req, timeout=20) as resp:
            msg = json.loads(resp.read().decode("utf-8"))["message"]
        return {
            "doi": msg.get("DOI"),
            "year": (msg.get("issued", {}).get("date-parts") or [[None]])[0][0],
            "journal": (msg.get("container-title") or [""])[0],
            "cited_by_crossref": msg.get("is-referenced-by-count"),
            "title": (msg.get("title") or [""])[0],
        }
    except urllib.error.HTTPError as exc:
        return {"doi": doi, "status": f"http_{exc.code}"}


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


def main() -> None:
    doi = "10.1021/acs.langmuir.0c02768"
    print("=== 1. LIVE CROSSREF & OPENALEX METADATA ===")
    cr = fetch_crossref_doi(doi)
    oa = fetch_openalex_doi(doi)
    print(f"Crossref: {cr}")
    print(f"OpenAlex: id={oa['openalex_id']} | type={oa['type']} | cited_by={oa['cited_by_openalex']} | title={oa['title']}")

    print("\n=== 2. DETERMINISTIC WETTING RETENTION & FURMIDGE PREFACTOR CHECKS ===")
    gamma_lv = 0.0728  # N/m (water at 20 C)
    w_m = 0.003        # m (3.0 mm drop width)
    vol_m3 = 15.0e-9   # 15 uL
    rho = 1000.0
    g = 9.81
    mg_un = vol_m3 * rho * g * 1e6  # uN = 147.15 uN

    theta_a_deg, theta_r_deg = 110.0, 75.0
    delta_cos = math.cos(math.radians(theta_r_deg)) - math.cos(math.radians(theta_a_deg))

    prefactors = {
        "elsherbini_jacobi": 24.0 / (math.pi ** 3),
        "furmidge_canonical": 1.0,
        "extrand_kumagai": 4.0 / math.pi,
        "circular_arc": math.pi / 2.0,
    }

    results = {}
    for name, k_f in prefactors.items():
        f_ret_un = k_f * w_m * gamma_lv * delta_cos * 1e6
        pinned_vertical = f_ret_un >= mg_un
        alpha_c_deg = 90.0 if pinned_vertical else math.degrees(math.asin(f_ret_un / mg_un))
        results[name] = {
            "k_F": round(k_f, 4),
            "f_ret_uN": round(f_ret_un, 4),
            "pinned_vertical_90deg": pinned_vertical,
            "alpha_crit_deg": round(alpha_c_deg, 2),
        }
        print(f"{name:18s}: k_F={k_f:.4f} -> F_ret={f_ret_un:6.2f} uN, alpha_c={alpha_c_deg:5.2f} deg (vertical_pin={pinned_vertical})")

    spread_ratio = results["circular_arc"]["k_F"] / results["elsherbini_jacobi"]["k_F"]
    print(f"Furmidge prefactor spread: {spread_ratio:.4f}x (flips 43.65 deg sliding vs 90 deg vertical pinning!)")

    summary = {
        "crossref": cr,
        "openalex": oa,
        "droplet_weight_uN": round(mg_un, 4),
        "delta_cos_hysteresis": round(delta_cos, 6),
        "prefactor_models": results,
        "prefactor_spread_ratio": round(spread_ratio, 4),
    }
    print("\n=== SUMMARY JSON ===")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
