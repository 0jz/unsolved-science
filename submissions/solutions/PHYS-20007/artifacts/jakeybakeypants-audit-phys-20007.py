#!/usr/bin/env python3
"""Reproducible spec audit script for PHYS-20007 (Non-equilibrium temperature).

1. Queries live Crossref and OpenAlex APIs for the target review paper
   (Casas-Vazquez & Jou 2003, Reports on Progress in Physics,
   DOI 10.1088/0034-4885/66/11/r03) to verify exact metadata and citations.
2. Runs an exact closed-form non-equilibrium steady-state (NESS) calculation for
   an overdamped Active Ornstein-Uhlenbeck Particle (AOUP) in a 1D harmonic
   trap V(x) = 0.5*k*x^2:
     gamma * x'(t) = -k*x + sqrt(2*gamma*kB*T0)*eta(t) + f_a(t)
     tau_a * f_a'(t) = -f_a + sqrt(2*D_a)*xi(t)
   with parameters kB=1, gamma=1, k=1, T0=1.0, D_a=2.0, tau_a=1.0.
   Demonstrates a 3.0x operational-temperature splitting on the exact same NESS:
   - Bath / high-frequency FDR temperature: T_FDR(inf) = T0 = 1.0
   - Configurational equipartition temperature: T_conf = T0 + D_a/(gamma + k*tau_a) = 2.0
   - Zero-frequency FDR effective temperature: T_FDR(0) = T0 + D_a/gamma = 3.0
   Proves that 'non-equilibrium temperature' is non-unique unless the probe
   observable, timescale, and zeroth-law thermometer coupling are specified.
"""

from __future__ import annotations

import json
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
        "year": msg.get("publication_year"),
        "journal": src.get("display_name"),
        "cited_by_openalex": msg.get("cited_by_count"),
        "title": msg.get("title"),
    }


def aoup_fdr_temperature(omega: float, t0: float, gamma: float, d_a: float, tau_a: float) -> float:
    """Exact FDR effective temperature T_FDR(w) = w * C_xx(w) / (2 * chi''(w))."""
    c_xx = (2.0 * gamma * t0 + 2.0 * d_a / (1.0 + (omega * tau_a) ** 2))
    two_chi_over_w = 2.0 * gamma
    return c_xx / two_chi_over_w


def main() -> None:
    doi = "10.1088/0034-4885/66/11/r03"
    print("=== 1. LIVE CROSSREF & OPENALEX METADATA ===")
    cr = fetch_crossref_doi(doi)
    oa = fetch_openalex_doi(doi)
    print(f"Crossref: DOI={cr['doi']} | year={cr['year']} | cited_by={cr['cited_by_crossref']} | journal={cr['journal']}")
    print(f"OpenAlex: id={oa['openalex_id']} | year={oa['year']} | cited_by={oa['cited_by_openalex']} | title={oa['title']}")

    print("\n=== 2. EXACT AOUP NESS TEMPERATURE NON-UNIQUENESS ===")
    t0, gamma, k, d_a, tau_a = 1.0, 1.0, 1.0, 2.0, 1.0
    # Exact stationary variance <x^2> = T0/k + D_a / (k * (gamma + k * tau_a))
    var_x = t0 / k + d_a / (k * (gamma + k * tau_a))
    t_conf = k * var_x
    t_fdr_0 = aoup_fdr_temperature(0.0, t0, gamma, d_a, tau_a)
    t_fdr_1 = aoup_fdr_temperature(1.0, t0, gamma, d_a, tau_a)
    t_fdr_inf = aoup_fdr_temperature(1e6, t0, gamma, d_a, tau_a)
    spread_ratio = t_fdr_0 / t_fdr_inf

    # Exact steady-state entropy production rate Sigma_NESS = D_a / (gamma * T0 * (1 + k*tau_a/gamma))
    # (Harada-Sasa equality relates Sigma_NESS to integral of spectral FDT violation)
    sigma_ness = (k * d_a) / (gamma * t0 * (gamma + k * tau_a))

    print(f"T_bath (= T_FDR(inf)): {t_fdr_inf:.6f}")
    print(f"T_conf (= k<x^2>):     {t_conf:.6f}")
    print(f"T_FDR(omega=1.0):      {t_fdr_1:.6f}")
    print(f"T_FDR(omega=0):        {t_fdr_0:.6f}")
    print(f"Operational temperature spread T_FDR(0)/T_bath = {spread_ratio:.2f}x")
    print(f"Exact NESS entropy production rate Sigma_NESS = {sigma_ness:.6f}")

    summary = {
        "crossref": cr,
        "openalex": oa,
        "aoup_params": {"T0": t0, "gamma": gamma, "k": k, "D_a": d_a, "tau_a": tau_a},
        "T_bath": round(t_fdr_inf, 6),
        "T_conf": round(t_conf, 6),
        "T_FDR_omega1": round(t_fdr_1, 6),
        "T_FDR_omega0": round(t_fdr_0, 6),
        "operational_spread_ratio": round(spread_ratio, 4),
        "sigma_ness": round(sigma_ness, 6),
    }
    print("\n=== SUMMARY JSON ===")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
