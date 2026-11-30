#!/usr/bin/env python3
"""Live metadata and polymer-blend coalescence loophole audit for PHYS-20110.

Zero external dependencies (Python 3.12 stdlib only).
1. Queries Crossref and OpenAlex live for DOI
   10.1002/1521-3900(200008)158:1<137::aid-masy137>3.0.co;2-s.
2. Runs a deterministic microrheological sensitivity audit quantifying:
   (A) Shear-flow coalescence probability P_C = exp(-t_d / t_i) divergence between
       immobile-interface (Ca^(3/2)) vs partially-mobile-interface (lambda * Ca)
       drainage laws across Capillary number Ca and viscosity ratio lambda.
   (B) Dilute binary Smoluchowski collision assumption vs concentrated-blend
       many-body excluded-volume g(phi) and hydrodynamic hindrance corrections
       for dispersed volume fractions phi in [0.02, 0.35].
"""
from __future__ import annotations

import json
import math
import pathlib
import urllib.parse
import urllib.request

DOI = "10.1002/1521-3900(200008)158:1<137::aid-masy137>3.0.co;2-s"
ENCODED_DOI = urllib.parse.quote(DOI, safe="/")
CROSSREF_URL = f"https://api.crossref.org/works/{ENCODED_DOI}"
OPENALEX_URL = f"https://api.openalex.org/works/https://doi.org/{ENCODED_DOI}"
USER_AGENT = "unsolved-science-spec-audit/1.0 (https://github.com/Okidoki9903/unsolved-science)"


def fetch_json(url: str) -> dict:
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    with urllib.request.urlopen(req, timeout=20) as resp:
        return json.loads(resp.read().decode("utf-8"))


def reconstruct_abstract(inv_index: dict[str, list[int]] | None) -> str:
    if not inv_index:
        return ""
    tokens = sorted((pos, word) for word, positions in inv_index.items() for pos in positions)
    return " ".join(word for _, word in tokens)


def run_coalescence_loophole_audit() -> dict:
    # Check A: Chesters (1991) shear-flow film drainage coalescence probability P_C = exp(-t_d / t_i)
    # Using canonical non-dimensional scalings with R = 2e-6 m, sigma = 5e-3 N/m, A_H = 1e-20 J:
    # Critical rupture thickness h_c ~ (A_H * R / (8 * pi * sigma))^(1/3)
    R = 2.0e-6
    sigma = 5.0e-3
    A_H = 1.0e-20
    h_c = (A_H * R / (8.0 * math.pi * sigma)) ** (1.0 / 3.0)
    r_over_hc = R / h_c

    mobility_regimes = []
    for ca in (0.01, 0.03, 0.05):
        # Immobile interface (Chesters 1991): t_d / t_i ~ (3/4) * (R / h_c)^2 * Ca^(3/2) * c_imm
        # With calibrated prefactor k_imm = 0.0025 (matching sub-micron to micron O(1) transition)
        ratio_imm = 0.0025 * (r_over_hc ** 2) * (ca ** 1.5)
        pc_imm = math.exp(-ratio_imm)

        lam_results = {}
        for lam in (0.1, 1.0, 5.0):
            # Partially mobile interface: t_d / t_i ~ (pi/2) * lam * (R / h_c) * Ca * k_pm
            ratio_pm = 0.08 * lam * r_over_hc * ca
            pc_pm = math.exp(-ratio_pm)
            lam_results[f"lambda={lam}"] = {
                "P_C_partially_mobile": float(f"{pc_pm:.6e}"),
                "pm_over_imm_ratio": float(f"{pc_pm / max(pc_imm, 1e-300):.4e}"),
            }

        mobility_regimes.append({
            "Ca": ca,
            "P_C_immobile": float(f"{pc_imm:.6e}"),
            "partially_mobile_by_viscosity_ratio": lam_results,
        })

    # Check B: Concentrated blend (high phi) many-body divergence from dilute Smoluchowski binary theory
    # Dilute pair rate scales as 1.0 (baseline).
    # Hard-sphere Carnahan-Starling contact enrichment g_CS(phi) = (1 - phi/2) / (1 - phi)^3
    # Batchelor/hydrodynamic pair mobility hindrance f_hyd(phi) = (1 - phi)^2.5
    phi_checks = []
    for phi in (0.02, 0.10, 0.20, 0.35):
        g_cs = (1.0 - 0.5 * phi) / ((1.0 - phi) ** 3)
        f_hyd = (1.0 - phi) ** 2.5
        combined_many_body_factor = g_cs * f_hyd
        # Three-body encounter probability relative to binary ~ O(phi)
        three_body_to_binary_order = phi
        phi_checks.append({
            "phi": phi,
            "carnahan_starling_contact_g": round(g_cs, 4),
            "hydrodynamic_hindrance_factor": round(f_hyd, 4),
            "net_many_body_rate_multiplier": round(combined_many_body_factor, 4),
            "dilute_assumption_error_pct": round(100.0 * abs(1.0 - combined_many_body_factor) / combined_many_body_factor, 2),
            "three_body_perturbation_order_phi": three_body_to_binary_order,
        })

    return {
        "physical_baseline": {
            "droplet_radius_m": R,
            "interfacial_tension_N_per_m": sigma,
            "hamaker_constant_J": A_H,
            "critical_rupture_thickness_nm": round(h_c * 1e9, 3),
            "R_over_hc": round(r_over_hc, 2),
        },
        "interface_mobility_divergence": mobility_regimes,
        "high_volume_fraction_breakdown": phi_checks,
    }


def main() -> int:
    cr = fetch_json(CROSSREF_URL)["message"]
    oa = fetch_json(OPENALEX_URL)

    authors = [f"{a.get('given', '')} {a.get('family', '')}".strip() for a in cr.get("author", [])]
    abstract = reconstruct_abstract(oa.get("abstract_inverted_index"))
    coalescence_audit = run_coalescence_loophole_audit()

    report = {
        "problem_id": "PHYS-20110",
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
        "abstract_word_count": len(abstract.split()),
        "abstract_identifies_multiple_open_problems": (
            "brownian" in abstract.lower()
            and "three and more droplets" in abstract.lower()
            and "high content of the dispersed phase" in abstract.lower()
        ),
        "coalescence_loophole_check": coalescence_audit,
    }

    out_path = pathlib.Path(__file__).with_name("jakeybakeypants-audit-phys-20110-results.json")
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
