#!/usr/bin/env python3
"""Live specification audit script for PHYS-20338 (TTU/LA-ODR two open problems vs PHYS-20339).

Zero external dependencies (Python 3.12 stdlib only).
Queries:
  1. OpenAlex REST API for PHYS-20338 (W7155494519) AND its self-resolution companion PHYS-20339 (W7155990094).
  2. Crossref lookup verifying neither ResearchGate DOI is Crossref-indexed.
  3. Deterministic Kubo Kramers-Kronig causality & 2-channel S-matrix unitarity audit on S^1.
"""

from __future__ import annotations

import cmath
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


def audit_openalex_pair() -> dict:
    _, oa_338 = fetch_json_or_status("https://api.openalex.org/works/https://doi.org/10.13140/rg.2.2.26358.77125")
    _, oa_339 = fetch_json_or_status("https://api.openalex.org/works/https://doi.org/10.13140/rg.2.2.26162.16327")
    cr_338, _ = fetch_json_or_status("https://api.crossref.org/works/10.13140/rg.2.2.26358.77125")
    cr_339, _ = fetch_json_or_status("https://api.crossref.org/works/10.13140/rg.2.2.26162.16327")

    return {
        "phys_20338": {
            "openalex_id": oa_338.get("id"),
            "title": oa_338.get("title"),
            "authors": [a.get("author", {}).get("display_name") for a in oa_338.get("authorships", [])],
            "is_oa": (oa_338.get("open_access") or {}).get("is_oa"),
            "has_abstract": bool(oa_338.get("abstract_inverted_index")),
            "crossref_http_status": cr_338,
        },
        "adjacent_companion_phys_20339": {
            "openalex_id": oa_339.get("id"),
            "title": oa_339.get("title"),
            "authors": [a.get("author", {}).get("display_name") for a in oa_339.get("authorships", [])],
            "is_oa": (oa_339.get("open_access") or {}).get("is_oa"),
            "has_abstract": bool(oa_339.get("abstract_inverted_index")),
            "crossref_http_status": cr_339,
        },
    }


def compute_kubo_kk_and_smatrix_audit() -> dict:
    """Verify Kramers-Kronig causality (causal vs acausal hypertime pole) & 2-channel unitarity."""
    # Causal susceptibility chi(w) = w0^2 / (w0^2 - w^2 - i*gamma*w): poles at Im(w) = -gamma/2 < 0
    # Acausal advanced/hypertime pole chi_acausal(w) = w0^2 / (w0^2 - w^2 + i*gamma*w): poles at Im(w) > 0
    w0 = 2.0
    gamma = 0.6
    w_eval = 1.2

    def chi_model(w: float, sign_i: float) -> complex:
        return (w0 * w0) / complex(w0 * w0 - w * w, -sign_i * gamma * w)

    # Evaluate Hilbert-transform principal-value integral over [-200, 200] skipping [w_eval-eps, w_eval+eps]
    def kk_re_from_im(sign_i: float) -> float:
        # Exact symmetric exclusion around w_eval
        r_max = 400.0
        n_half = 40000
        dw = (r_max - 1e-5) / n_half
        total = 0.0
        for side in (-1.0, 1.0):
            for k in range(n_half):
                wp = w_eval + side * (1e-5 + (k + 0.5) * dw)
                im_val = chi_model(wp, sign_i).imag
                total += (im_val / (wp - w_eval)) * dw
        return total / math.pi

    re_causal_exact = chi_model(w_eval, +1.0).real
    re_causal_kk = kk_re_from_im(+1.0)
    re_acausal_exact = chi_model(w_eval, -1.0).real
    re_acausal_kk = kk_re_from_im(-1.0)

    # 2x2 S-matrix unitarity: physical scattering S_phys = exp(i * H_herm) vs hypertime ghost-coupled S_ghost
    theta = 0.7
    s_phys = [
        [complex(math.cos(theta), 0.0), complex(0.0, math.sin(theta))],
        [complex(0.0, math.sin(theta)), complex(math.cos(theta), 0.0)],
    ]
    # Indefinite-metric (pseudo-unitary) hypertime channel eta = diag(1, -1) -> cosh/sinh instead of cos/sin
    s_ghost = [
        [complex(math.cosh(theta), 0.0), complex(math.sinh(theta), 0.0)],
        [complex(math.sinh(theta), 0.0), complex(math.cosh(theta), 0.0)],
    ]

    def unitarity_defect(s: list[list[complex]]) -> float:
        # ||S^dagger S - I||_F
        acc = 0.0
        for i in range(2):
            for j in range(2):
                val = sum(s[k][i].conjugate() * s[k][j] for k in range(2)) - (1.0 if i == j else 0.0)
                acc += abs(val) ** 2
        return math.sqrt(acc)

    return {
        "kubo_kramers_kronig_at_w_1.2": {
            "causal_exact_Re": round(re_causal_exact, 5),
            "causal_KK_integral_Re": round(re_causal_kk, 5),
            "causal_KK_error": round(abs(re_causal_exact - re_causal_kk), 6),
            "acausal_exact_Re": round(re_acausal_exact, 5),
            "acausal_KK_integral_Re": round(re_acausal_kk, 5),
            "acausal_KK_violation": round(abs(re_acausal_exact - re_acausal_kk), 5),
        },
        "s_matrix_unitarity_defect_Frobenius": {
            "unitary_S_phys_defect": round(unitarity_defect(s_phys), 12),
            "pseudo_unitary_hypertime_ghost_defect": round(unitarity_defect(s_ghost), 5),
        },
    }


def main() -> int:
    provenance = audit_openalex_pair()
    kubo_smat = compute_kubo_kk_and_smatrix_audit()

    if "Resolution" not in (provenance["adjacent_companion_phys_20339"]["title"] or ""):
        raise RuntimeError("Companion resolution title mismatch.")

    summary = {
        "problem_id": "PHYS-20338",
        "provenance_audit": provenance,
        "kubo_and_smatrix_audit": kubo_smat,
    }
    out_path = Path(__file__).with_name("jakeybakeypants-audit-phys-20338-results.json")
    out_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
