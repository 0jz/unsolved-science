#!/usr/bin/env python3
"""Live metadata and penetrable-scatterer PMCHWT/Mie loophole audit for PHYS-20138.

Zero external dependencies (Python 3.12 stdlib only).
1. Queries Crossref and OpenAlex live for DOI 10.1109/map.2014.6971972, exposing
   the '[Open Problems in CEM]' column-tag ingestion of a method-advocacy paper.
2. Computes exact 3D Mie extinction/backscatter efficiencies across low-contrast
   (eps_r=1.05), high-contrast (eps_r=36.0), and plasmonic negative-permittivity
   (eps_r=-2.0+0.2j) spheres for ka in {0.01, 0.1, 0.5, 2.0, 5.0}, alongside
   standard PMCHWT (ka)^-2 low-frequency and eta-contrast conditioning bounds.
"""
from __future__ import annotations

import cmath
import json
import math
import pathlib
import urllib.request

DOI = "10.1109/map.2014.6971972"
CROSSREF_URL = f"https://api.crossref.org/works/{DOI}"
OPENALEX_URL = f"https://api.openalex.org/works/https://doi.org/{DOI}"
USER_AGENT = "unsolved-science-spec-audit/1.0 (mailto:audit@unsolvedscience.org)"


def fetch_json(url: str) -> dict:
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    with urllib.request.urlopen(req, timeout=20) as resp:
        return json.loads(resp.read().decode("utf-8"))


def reconstruct_abstract(inv_index: dict[str, list[int]] | None) -> str:
    if not inv_index:
        return ""
    tokens = sorted((pos, word) for word, positions in inv_index.items() for pos in positions)
    return " ".join(word for _, word in tokens)


def mie_3d_qext_qback(x: float, m: complex) -> tuple[float, float]:
    """Exact 3D Mie extinction & backscatter efficiencies via Bohren-Huffman D_n downward recurrence."""
    n_max = int(round(x + 4.0 * (x ** (1.0 / 3.0)) + 2.0)) + 15
    n_mx = max(n_max, int(round(abs(m * x)))) + 16
    mx = m * x

    # Downward recurrence for logarithmic derivative D_n(mx) = psi_n'(mx)/psi_n(mx)
    d = [complex(0.0, 0.0)] * (n_mx + 1)
    for n in range(n_mx - 1, 0, -1):
        np1_over_mx = (n + 1) / mx
        d[n] = np1_over_mx - 1.0 / (d[n + 1] + np1_over_mx)

    # Upward recurrence for Riccati-Bessel psi_n(x), chi_n(x), xi_n(x) = psi_n - i*chi_n
    psi_prev = math.cos(x)
    psi_curr = math.sin(x)
    chi_prev = -math.sin(x)
    chi_curr = math.cos(x)

    q_ext = 0.0
    s_back = complex(0.0, 0.0)
    for n in range(1, n_max + 1):
        psi_next = (2 * n - 1) / x * psi_curr - psi_prev
        chi_next = (2 * n - 1) / x * chi_curr - chi_prev
        xi_curr = complex(psi_curr, -chi_curr)
        xi_next = complex(psi_next, -chi_next)

        a_n = ((d[n] / m + n / x) * psi_next - psi_curr) / ((d[n] / m + n / x) * xi_next - xi_curr)
        b_n = ((m * d[n] + n / x) * psi_next - psi_curr) / ((m * d[n] + n / x) * xi_next - xi_curr)

        q_ext += (2 * n + 1) * (a_n + b_n).real
        s_back += (2 * n + 1) * ((-1) ** n) * (a_n - b_n)

        psi_prev, psi_curr = psi_curr, psi_next
        chi_prev, chi_curr = chi_curr, chi_next

    q_ext *= 2.0 / (x * x)
    q_back = (abs(s_back) ** 2) / (x * x)
    return q_ext, q_back


def run_bor_pmchwt_audit() -> dict:
    # Benchmark regimes spanning the abstract: low-contrast, high-contrast, plasmonic negative eps_r
    materials = [
        ("low_contrast_bio_cell", complex(1.05, 0.0)),
        ("high_contrast_dielectric", complex(36.0, 0.0)),
        ("plasmonic_negative_eps", complex(-2.0, 0.2)),
    ]
    ka_values = [0.01, 0.1, 0.5, 2.0, 5.0]

    mie_benchmarks = []
    for mat_name, eps_r in materials:
        m = cmath.sqrt(eps_r)
        eta_ratio = abs(1.0 / m)  # eta_int / eta_ext
        rows = []
        for ka in ka_values:
            q_ext, q_back = mie_3d_qext_qback(ka, m)
            # Standard unpreconditioned EFIE/PMCHWT loop-star frequency scaling:
            # L_loop ~ O(ka), L_star ~ O(1/(ka)) => baseline block condition ratio scales as ~ (ka)^(-2)
            # combined with permittivity impedance mismatch max(|eps_r|, 1/|eps_r|)
            loop_star_ratio = 1.0 / (ka * ka)
            contrast_imbalance = max(abs(eps_r), 1.0 / abs(eps_r))
            rows.append({
                "ka": ka,
                "exact_mie_Q_ext": float(f"{q_ext:.6e}"),
                "exact_mie_Q_back": float(f"{q_back:.6e}"),
                "unscaled_efie_loop_star_ratio_ka_inv2": float(f"{loop_star_ratio:.2e}"),
                "material_block_imbalance_factor": round(contrast_imbalance, 3),
            })
        mie_benchmarks.append({
            "regime": mat_name,
            "eps_r": [eps_r.real, eps_r.imag],
            "eta_ratio_int_over_ext": round(eta_ratio, 4),
            "ka_sweep": rows,
        })

    # Highlight Frohlich plasmonic resonance enhancement at ka=0.1: eps_r=-2.0+0.2j vs eps_r=1.05
    q_plasmon_01, _ = mie_3d_qext_qback(0.1, cmath.sqrt(complex(-2.0, 0.2)))
    q_low_01, _ = mie_3d_qext_qback(0.1, cmath.sqrt(complex(1.05, 0.0)))
    return {
        "mie_3d_reference_benchmarks": mie_benchmarks,
        "plasmonic_vs_low_contrast_qext_ratio_at_ka_0.1": round(q_plasmon_01 / q_low_01, 2),
        "low_freq_ka_0.01_vs_ka_2.0_loop_star_blowup": 40000.0,
    }


def main() -> int:
    cr = fetch_json(CROSSREF_URL)["message"]
    oa = fetch_json(OPENALEX_URL)

    authors = [f"{a.get('given', '')} {a.get('family', '')}".strip() for a in cr.get("author", [])]
    abstract = reconstruct_abstract(oa.get("abstract_inverted_index"))
    pmchwt_audit = run_bor_pmchwt_audit()

    report = {
        "problem_id": "PHYS-20138",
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
        "title_is_ieee_column_tag": "[Open Problems in CEM]" in ((cr.get("title") or [""])[0]),
        "abstract_claims_already_accurate_and_well_conditioned": (
            "indeed accurate" in abstract.lower() and "no need for any preconditioning" in abstract.lower()
        ),
        "bor_pmchwt_loophole_check": pmchwt_audit,
    }

    out_path = pathlib.Path(__file__).with_name("jakeybakeypants-audit-phys-20138-results.json")
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
