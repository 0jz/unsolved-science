#!/usr/bin/env python3
"""Live specification audit script for PHYS-20337 (Clean Cosmological Unified Theory, RG preprint).

Zero external dependencies (Python 3.12 stdlib only).
Queries:
  1. OpenAlex REST API (doi:10.13140/rg.2.2.21837.60649) & Crossref status for provenance audit.
  2. arXiv Atom API (1807.06209, Planck 2018 cosmological parameters) for observational anchor.
  3. Deterministic flat-LCDM FLRW Friedmann quadrature & vacuum-energy hierarchy check.
"""

from __future__ import annotations

import json
import math
import time
import urllib.error
import urllib.request
import xml.etree.ElementTree as ET
from pathlib import Path

# CODATA 2022 / SI physical constants
C_LIGHT = 2.99792458e8
G_NEWT = 6.67430e-11
HBAR = 1.054571817e-34
MPC_M = 3.0856775814913673e22
SEC_PER_GYR = 3.15576e16

USER_AGENT = "unsolved-science-spec-audit/1.0 (mailto:audit@unsolvedscience.org)"


def fetch_text(url: str, timeout: int = 20) -> str:
    for attempt in range(3):
        req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
        try:
            with urllib.request.urlopen(req, timeout=timeout) as resp:
                return resp.read().decode("utf-8")
        except urllib.error.HTTPError as exc:
            if exc.code in (429, 503) and attempt < 2:
                time.sleep(1.5 * (attempt + 1))
                continue
            raise
    raise RuntimeError(f"Failed to fetch {url}")


def audit_provenance_and_planck() -> dict:
    oa = json.loads(fetch_text("https://api.openalex.org/works/https://doi.org/10.13140/rg.2.2.21837.60649"))
    crossref_status = "ok"
    try:
        fetch_text("https://api.crossref.org/works/10.13140/rg.2.2.21837.60649")
    except urllib.error.HTTPError as exc:
        crossref_status = f"HTTP_{exc.code}"

    arxiv_xml = fetch_text("https://export.arxiv.org/api/query?id_list=1807.06209")
    root = ET.fromstring(arxiv_xml)
    ns = {"atom": "http://www.w3.org/2005/Atom"}
    entry = root.find("atom:entry", ns)
    planck_title = (entry.findtext("atom:title", default="", namespaces=ns) or "").strip().replace("\n", " ")

    return {
        "openalex_id": oa.get("id"),
        "openalex_title": oa.get("title"),
        "authors": [a.get("author", {}).get("display_name") for a in oa.get("authorships", [])],
        "publication_year": oa.get("publication_year"),
        "cited_by_count": oa.get("cited_by_count"),
        "is_oa": (oa.get("open_access") or {}).get("is_oa"),
        "oa_url": (oa.get("open_access") or {}).get("oa_url"),
        "has_abstract_in_openalex": bool(oa.get("abstract_inverted_index")),
        "crossref_lookup_status": crossref_status,
        "planck2018_arxiv_ref": {"id": "1807.06209", "title": planck_title},
    }


def compute_lcdm_observational_constraints() -> dict:
    """Exact Simpson/midpoint FLRW age & Planck vacuum-energy ratio using Planck 2018 TT,TE,EE+lowE+lensing."""
    h0_km_s_mpc = 67.36
    omega_m = 0.3153
    omega_r = 9.15e-5
    omega_lambda = 1.0 - omega_m - omega_r

    h0_s_inv = (h0_km_s_mpc * 1000.0) / MPC_M
    # t_0 = (1/H0) * integral_0^1 da / (a * sqrt(Omega_r/a^4 + Omega_m/a^3 + Omega_lambda))
    n_steps = 20000
    da = 1.0 / n_steps
    integral = 0.0
    for i in range(n_steps):
        a = (i + 0.5) * da
        e_a = math.sqrt(omega_r / (a ** 4) + omega_m / (a ** 3) + omega_lambda)
        integral += da / (a * e_a)
    t0_gyr = (integral / h0_s_inv) / SEC_PER_GYR

    # Critical density rho_c = 3 H0^2 / (8 pi G) in kg/m^3; rho_Lambda = Omega_Lambda * rho_c
    rho_lambda_kg_m3 = omega_lambda * (3.0 * h0_s_inv * h0_s_inv) / (8.0 * math.pi * G_NEWT)
    # Planck mass density rho_Pl = c^5 / (hbar * G^2) in kg/m^3
    rho_planck_kg_m3 = (C_LIGHT ** 5) / (HBAR * (G_NEWT ** 2))
    log10_hierarchy = math.log10(rho_lambda_kg_m3 / rho_planck_kg_m3)
    q0 = 0.5 * omega_m + omega_r - omega_lambda

    return {
        "H0_km_s_Mpc": h0_km_s_mpc,
        "Omega_m": omega_m,
        "Omega_Lambda": round(omega_lambda, 6),
        "deceleration_q0": round(q0, 5),
        "flrw_age_Gyr": round(t0_gyr, 3),
        "rho_Lambda_kg_m3": float(f"{rho_lambda_kg_m3:.3e}"),
        "rho_Planck_kg_m3": float(f"{rho_planck_kg_m3:.3e}"),
        "log10_rho_Lambda_over_rho_Planck": round(log10_hierarchy, 2),
    }


def main() -> int:
    provenance = audit_provenance_and_planck()
    lcdm = compute_lcdm_observational_constraints()

    summary = {
        "problem_id": "PHYS-20337",
        "provenance_audit": provenance,
        "lcdm_observational_constraints": lcdm,
    }
    out_path = Path(__file__).with_name("jakeybakeypants-audit-phys-20337-results.json")
    out_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
