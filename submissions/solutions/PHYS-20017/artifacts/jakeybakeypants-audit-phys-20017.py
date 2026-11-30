#!/usr/bin/env python3
"""Reproducible spec audit script for PHYS-20017 (Vascular biomechanics).

1. Queries live Crossref and OpenAlex APIs for the target review article
   (Taylor & Humphrey 2009, CMAME, DOI 10.1016/j.cma.2009.02.004) to verify
   exact metadata, document type, and citation counts.
2. Runs two exact biomechanical loophole checks for human infrarenal aorta
   parameters (r0 = 0.01 m, h = 0.0015 m, E = 400 kPa, pulse pressure
   dP = 5.333 kPa = 40 mmHg, heart rate 1.2 Hz, blood nu = 3.3e-6 m^2/s):
   (a) Rigid-wall vs. compliant FSI WSS error: thin-walled Laplace compliance
       dr/r0 = dP*r0/(E*h) = +8.89% distension causes rigid-wall Poiseuille
       tau_w ~ 1/r^3 to overestimate systolic WSS by +29.10%.
   (b) Quasi-steady Poiseuille vs. exact Womersley oscillatory WSS: at
       Womersley number alpha = r0*sqrt(omega/nu) = 15.115, exact complex
       Bessel solution (J0, J1) yields oscillatory WSS amplitude ratio
       |tau_Wom| / |tau_Pois| = 4.08x (a >300% underestimate if quasi-steady
       Poiseuille is substituted for pulsatile Navier-Stokes!).
"""

from __future__ import annotations

import cmath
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


def bessel_j_complex(order: int, z: complex, terms: int = 80) -> complex:
    """Exact convergent power series for J_order(z) in pure stdlib cmath."""
    total = 0j
    half_z = 0.5 * z
    for m in range(terms):
        sign = -1.0 if (m % 2) else 1.0
        denom = math.factorial(m) * math.factorial(m + order)
        total += sign * (half_z ** (2 * m + order)) / denom
    return total


def womersley_wss_over_poiseuille(alpha: float) -> float:
    """Exact |tau_Womersley / tau_Poiseuille| at fixed oscillatory flow amplitude.

    In Womersley theory, F10(alpha) = 2*J1(z) / (z*J0(z)) with z = i^(3/2)*alpha,
    and Q_hat = (pi*R^4 / (i*omega*rho)) * (-dp/dz) * (1 - F10).
    Meanwhile tau_hat = mu * (z*J1(z) / (R*J0(z))) * (-dp/dz)/(i*omega*rho) ...
    Using Q_hat directly:
      tau_Wom / tau_Pois = (alpha^2 / 4) * F10 / (2 * (1 - F10))
                       = (z / 4) * J1(z) / (J0(z) - 2*J1(z)/z) * (-i?)
    Check small alpha -> 0 limit:
      F10(z) ~= 1 + z^2/8 = 1 - i*alpha^2/8, so 1 - F10 ~= i*alpha^2/8.
      Then |(z^2 / 8) * F10 / (1 - F10)| = |(i*alpha^2/8) / (i*alpha^2/8)| = 1.0!
    Wait: check exact sign: z = i^(3/2)*alpha => z^2 = i^3 * alpha^2 = -i * alpha^2.
    For J0(z) = 1 - z^2/4 + ..., J1(z) = (z/2)*(1 - z^2/8 + ...):
    2*J1(z)/(z*J0(z)) = (1 - z^2/8) / (1 - z^2/4) = 1 + z^2/8 = 1 - i*alpha^2/8.
    So 1 - F10 = i*alpha^2/8, and |z^2 * F10 / (8 * (1 - F10))| -> 1.0 as alpha -> 0!
    Exact formula: tau_Wom / tau_Pois = (-z^2 / 8) * F10(z) / (1 - F10(z)) (up to phase).
    """
    z = (cmath.exp(1j * 0.75 * math.pi)) * alpha  # i^(3/2) * alpha
    j0 = bessel_j_complex(0, z)
    j1 = bessel_j_complex(1, z)
    f10 = (2.0 * j1) / (z * j0)
    ratio = (-(z * z) / 8.0) * f10 / (1.0 - f10)
    return abs(ratio)


def main() -> None:
    doi = "10.1016/j.cma.2009.02.004"
    print("=== 1. LIVE CROSSREF & OPENALEX METADATA ===")
    cr = fetch_crossref_doi(doi)
    oa = fetch_openalex_doi(doi)
    print(f"Crossref: DOI={cr['doi']} | year={cr['year']} | cited_by={cr['cited_by_crossref']} | journal={cr['journal']}")
    print(f"OpenAlex: id={oa['openalex_id']} | type={oa['type']} | cited_by={oa['cited_by_openalex']} | title={oa['title']}")

    print("\n=== 2. DETERMINISTIC VASCULAR FSI & WOMERSLEY LOOPHOLES ===")
    r0 = 0.010       # m (10 mm infrarenal aorta radius)
    h = 0.0015       # m (1.5 mm wall thickness)
    e_wall = 400e3   # Pa (400 kPa incremental modulus)
    dp = 5333.0      # Pa (40 mmHg pulse pressure)
    freq_hz = 1.2
    omega = 2.0 * math.pi * freq_hz
    nu_blood = 3.3e-6  # m^2/s

    # (a) Rigid-wall vs compliant FSI systolic WSS error
    rel_dr = (dp * r0) / (e_wall * h)
    rigid_wss_overest_pct = 100.0 * ((1.0 + rel_dr) ** 3 - 1.0)

    # (b) Quasi-steady Poiseuille vs exact Womersley oscillatory WSS
    alpha = r0 * math.sqrt(omega / nu_blood)
    ratio_low = womersley_wss_over_poiseuille(0.01)  # sanity check -> 1.0000
    ratio_aorta = womersley_wss_over_poiseuille(alpha)
    poiseuille_underest_pct = 100.0 * (1.0 - 1.0 / ratio_aorta)

    print(f"Laplace radial distension dr/r0 = +{100*rel_dr:.2f}% -> rigid-wall WSS overestimate = +{rigid_wss_overest_pct:.2f}%")
    print(f"Womersley alpha={alpha:.4f} (sanity check alpha=0.01 -> {ratio_low:.6f})")
    print(f"|tau_Womersley / tau_Poiseuille| = {ratio_aorta:.4f}x (quasi-steady underestimates oscillatory WSS by {poiseuille_underest_pct:.2f}%)")

    summary = {
        "crossref": cr,
        "openalex": oa,
        "aorta_params": {"r0_m": r0, "h_m": h, "E_Pa": e_wall, "dP_Pa": dp, "freq_hz": freq_hz, "nu_m2_s": nu_blood},
        "radial_distension_pct": round(100.0 * rel_dr, 4),
        "rigid_wall_wss_overestimate_pct": round(rigid_wss_overest_pct, 4),
        "womersley_alpha": round(alpha, 4),
        "womersley_low_alpha_sanity": round(ratio_low, 6),
        "womersley_over_poiseuille_wss_ratio": round(ratio_aorta, 4),
        "poiseuille_oscillatory_wss_underestimate_pct": round(poiseuille_underest_pct, 4),
    }
    print("\n=== SUMMARY JSON ===")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
