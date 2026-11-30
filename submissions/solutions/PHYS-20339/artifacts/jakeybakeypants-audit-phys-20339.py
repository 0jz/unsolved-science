#!/usr/bin/env python3
"""Live specification audit script for PHYS-20339 (Resolution of TTU/LA-ODR on compact S^1).

Zero external dependencies (Python 3.12 stdlib only).
Queries:
  1. OpenAlex REST API (W7155990094) & Crossref status for PHYS-20339 + predecessor PHYS-20338.
  2. Deterministic compact-S^1 Matsubara sum exact coth identity & hypertime KK decoupling check.
"""

from __future__ import annotations

import json
import math
import time
import urllib.error
import urllib.request
from pathlib import Path

USER_AGENT = "unsolved-science-spec-audit/1.0 (mailto:audit@unsolvedscience.org)"


def fetch_json_or_status(url: str, timeout: int = 20) -> tuple[int, dict | None]:
    for attempt in range(3):
        req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
        try:
            with urllib.request.urlopen(req, timeout=timeout) as resp:
                return resp.status, json.loads(resp.read().decode("utf-8"))
        except urllib.error.HTTPError as exc:
            if exc.code in (429, 503) and attempt < 2:
                time.sleep(1.5 * (attempt + 1))
                continue
            return exc.code, None
    raise RuntimeError(f"Failed to fetch {url}")


def audit_openalex_and_crossref() -> dict:
    _, oa_339 = fetch_json_or_status("https://api.openalex.org/works/https://doi.org/10.13140/rg.2.2.26162.16327")
    _, oa_338 = fetch_json_or_status("https://api.openalex.org/works/https://doi.org/10.13140/rg.2.2.26358.77125")
    cr_339, _ = fetch_json_or_status("https://api.crossref.org/works/10.13140/rg.2.2.26162.16327")

    return {
        "phys_20339": {
            "openalex_id": oa_339.get("id"),
            "title": oa_339.get("title"),
            "authors": [a.get("author", {}).get("display_name") for a in oa_339.get("authorships", [])],
            "publication_year": oa_339.get("publication_year"),
            "cited_by_count": oa_339.get("cited_by_count"),
            "is_oa": (oa_339.get("open_access") or {}).get("is_oa"),
            "oa_url": (oa_339.get("open_access") or {}).get("oa_url"),
            "has_abstract": bool(oa_339.get("abstract_inverted_index")),
            "openalex_topics": [
                {"topic": t.get("display_name"), "subfield": (t.get("subfield") or {}).get("display_name")}
                for t in oa_339.get("topics", [])[:3]
            ],
            "crossref_http_status": cr_339,
        },
        "predecessor_phys_20338_id": oa_338.get("id"),
        "predecessor_phys_20338_title": oa_338.get("title"),
    }


def compute_s1_matsubara_and_kk_suppression() -> dict:
    """Verify exact S^1 Matsubara sum identity and TeV-scale KK hypertime mode suppression."""
    w0 = 1.5
    beta_vals = [0.5, 2.0, 5.0]
    matsubara_checks = []
    for beta in beta_vals:
        # Exact analytic sum: (w0 / 2) * coth(beta * w0 / 2)
        analytic = (w0 / 2.0) / math.tanh(beta * w0 / 2.0)
        # Finite partial sum |n| <= 2000 plus asymptotic tail correction 2 * (w0^2 / beta) * integral_{N+0.5}^inf dn / (2pi n / beta)^2
        n_cut = 2000
        partial = (1.0 / beta) * (1.0 + 2.0 * sum((w0 * w0) / (w0 * w0 + (2.0 * math.pi * n / beta) ** 2) for n in range(1, n_cut + 1)))
        tail = (beta * w0 * w0) / (2.0 * math.pi * math.pi * (n_cut + 0.5))
        numeric = partial + tail
        matsubara_checks.append({
            "beta_tau": beta,
            "analytic_coth": round(analytic, 8),
            "matsubara_sum_with_tail": round(numeric, 8),
            "abs_residual": round(abs(analytic - numeric), 10),
        })

    # Kaluza-Klein hypertime correction (E_probe / M_KK)^2 at E_probe = 1 TeV (1e3 GeV)
    e_lhc_gev = 1.0e3
    kk_scales_gev = [
        ("excluded_subTeV_500GeV", 5.0e2),
        ("LHC_frontier_10TeV", 1.0e4),
        ("GUT_scale_1e16GeV", 1.0e16),
        ("Planck_scale_1.22e19GeV", 1.2209e19),
    ]
    kk_suppression = []
    for label, m_kk_gev in kk_scales_gev:
        ratio_sq = (e_lhc_gev / m_kk_gev) ** 2
        kk_suppression.append({
            "compactification_scale": label,
            "M_KK_GeV": m_kk_gev,
            "dimensionless_correction_at_1TeV": float(f"{ratio_sq:.3e}"),
        })

    return {
        "matsubara_s1_sum_checks": matsubara_checks,
        "hypertime_kk_decoupling_at_1TeV": kk_suppression,
    }


def main() -> int:
    provenance = audit_openalex_and_crossref()
    s1_checks = compute_s1_matsubara_and_kk_suppression()

    if "Resolution" not in (provenance["phys_20339"]["title"] or ""):
        raise RuntimeError("Unexpected OpenAlex title for PHYS-20339.")

    summary = {
        "problem_id": "PHYS-20339",
        "provenance_audit": provenance,
        "compact_s1_kubo_audit": s1_checks,
    }
    out_path = Path(__file__).with_name("jakeybakeypants-audit-phys-20339-results.json")
    out_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
