#!/usr/bin/env python3
"""Live metadata and NEO physical-property degeneracy audit for PHYS-20178.

Zero external dependencies (Python 3.12 stdlib only).
1. Queries Crossref and OpenAlex live for DOI 10.1016/s0273-1177(01)00490-2,
   verifying 2001 4-page 6-ref note, closed OA, and zero abstract in both APIs.
2. Runs deterministic NEO physical-property scaling checks:
   (A) Optical H_V -> Diameter & Impact Kinetic Energy degeneracy across true
       NEO geometric albedos p_V in [0.03, 0.45] vs fixed p_V = 0.14 proxy.
   (B) Strengthless rubble-pile spin barrier vs cohesive (C = 500 Pa) critical
       rotation period across diameters D in [10 m, 5 km].
"""
from __future__ import annotations

import json
import math
import pathlib
import time
import urllib.error
import urllib.request

DOI = "10.1016/s0273-1177(01)00490-2"
CROSSREF_URL = f"https://api.crossref.org/works/{DOI}"
OPENALEX_URL = f"https://api.openalex.org/works/https://doi.org/{DOI}"
USER_AGENT = "unsolved-science-audit/1.0 (mailto:audit@unsolvedscience.org)"

G_SI = 6.67430e-11


def fetch_json(url: str) -> dict:
    for attempt in range(4):
        try:
            req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
            with urllib.request.urlopen(req, timeout=20) as resp:
                return json.loads(resp.read().decode("utf-8"))
        except urllib.error.HTTPError as exc:
            if exc.code == 429 and attempt < 3:
                time.sleep(1.5 * (attempt + 1))
                continue
            raise
    raise RuntimeError(f"Failed to fetch {url}")


def neo_diameter_m(h_mag: float, p_v: float) -> float:
    return (1329000.0 / math.sqrt(p_v)) * (10.0 ** (-0.2 * h_mag))


def run_neo_loophole_audit() -> dict:
    # Check A: Optical H_V = 20.0 NEO diameter & impact kinetic energy (v=20 km/s, rho=2000 kg/m^3)
    h_mag = 20.0
    rho_bulk = 2000.0
    v_imp = 20000.0
    d_default = neo_diameter_m(h_mag, 0.14)
    e_default_mt = (0.5 * (math.pi / 6.0) * (d_default ** 3) * rho_bulk * v_imp * v_imp) / 4.184e15

    albedo_cases = []
    for taxon, pv in (("C_dark_carbonaceous", 0.03), ("D_primitive", 0.05), ("S_default_proxy", 0.14), ("S_stony", 0.25), ("E_enstatite", 0.45)):
        d_m = neo_diameter_m(h_mag, pv)
        e_mt = (0.5 * (math.pi / 6.0) * (d_m ** 3) * rho_bulk * v_imp * v_imp) / 4.184e15
        albedo_cases.append({
            "taxon": taxon,
            "albedo_pV": pv,
            "diameter_m": round(d_m, 2),
            "diameter_ratio_vs_0.14": round(d_m / d_default, 3),
            "impact_energy_megatons_TNT": round(e_mt, 2),
            "energy_ratio_vs_0.14": round(e_mt / e_default_mt, 3),
        })

    # Check B: Cohesive vs strengthless critical rotation period P_min(D)
    # Centrifugal stress sigma_c ~ (1/6) * rho * omega^2 * R^2 vs self-gravity (2*pi/3)*G*rho^2*R^2 + cohesion C
    # => omega_crit^2 = 4*pi*G*rho/3 + 6*C / (rho * R^2)
    cohesion_pa = 500.0
    p_grav_only_h = math.sqrt(3.0 * math.pi / (G_SI * rho_bulk)) / 3600.0
    spin_cases = []
    for d_m in (20.0, 100.0, 300.0, 1000.0, 5000.0):
        r_m = 0.5 * d_m
        omega_coh2 = (4.0 * math.pi * G_SI * rho_bulk / 3.0) + (6.0 * cohesion_pa) / (rho_bulk * r_m * r_m)
        p_coh_h = (2.0 * math.pi / math.sqrt(omega_coh2)) / 3600.0
        spin_cases.append({
            "diameter_m": d_m,
            "gravity_only_P_crit_hr": round(p_grav_only_h, 3),
            "cohesive_500Pa_P_crit_hr": round(p_coh_h, 4),
            "spin_rate_boost_factor": round(p_grav_only_h / p_coh_h, 2),
        })

    return {
        "optical_HV20_albedo_degeneracy": albedo_cases,
        "rotational_spin_barrier_rho2000": spin_cases,
    }


def main() -> int:
    cr = fetch_json(CROSSREF_URL)["message"]
    oa = fetch_json(OPENALEX_URL)

    authors = [f"{a.get('given', '')} {a.get('family', '')}".strip() for a in cr.get("author", [])]
    neo_audit = run_neo_loophole_audit()

    report = {
        "problem_id": "PHYS-20178",
        "doi": DOI,
        "crossref_title": (cr.get("title") or [""])[0],
        "authors": authors,
        "journal": (cr.get("container-title") or [""])[0],
        "volume": cr.get("volume"),
        "issue": cr.get("issue"),
        "pages": cr.get("page"),
        "published": cr.get("published", {}).get("date-parts", [[]])[0],
        "crossref_cited_by_count": cr.get("is-referenced-by-count"),
        "crossref_references_count": cr.get("references-count"),
        "openalex_id": oa.get("id"),
        "openalex_cited_by_count": oa.get("cited_by_count"),
        "openalex_open_access": oa.get("open_access"),
        "has_openalex_abstract": bool(oa.get("abstract_inverted_index")),
        "has_crossref_abstract": bool(cr.get("abstract")),
        "neo_loophole_check": neo_audit,
    }

    out_path = pathlib.Path(__file__).with_name("jakeybakeypants-audit-phys-20178-results.json")
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
