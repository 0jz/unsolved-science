#!/usr/bin/env python3
"""Deterministic anti-loophole audit & fractional-calculus checks for FORM-20033.

Audits Diethelm, Kiryakova, Luchko, Tenreiro Machado & Tarasov (2022),
"Trends, directions for further research, and some open problems of fractional
calculus" (Nonlinear Dynamics, doi:10.1007/s11071-021-07158-9) against its
catalog spec (tier1_formal / exact_numeric_verifier, Applied Mathematics).

Uses only Python 3.12 standard library. Demonstrates:
1) Live Crossref, OpenAlex, and arXiv provenance checks.
2) Exact operator & Leibniz-rule pitfalls at alpha=1/2:
   - Caputo D^{1/2}(t^2) = 8/(3*sqrt(pi)) * t^{3/2} vs naive Leibniz
     2*t*D^{1/2}(t) = 4/sqrt(pi) * t^{3/2} -> exact factor 3/2 (50%) error.
   - Caputo D^{1/2}(t) grows as 2*sqrt(t/pi) -> inf, whereas non-singular
     Caputo-Fabrizio (M=1) saturates at 2*(1 - e^{-t}) <= 2.
3) Nonlocal memory & singularity-order loopholes on Caputo FDE
   D^{0.5} y(t) = -y(t), y(0)=1 (exact E_{0.5}(-sqrt(t)) = exp(t)*erfc(sqrt(t))):
   - Short-memory truncation (W=20 steps) underestimates the algebraic t^{-1/2}
     tail at t=20 by >2x compared to full-memory L1 & exact Mittag-Leffler.
   - Uniform-mesh L1 empirical convergence order near t=0 drops to ~O(dt^{0.5})
     (below smooth O(dt^{1.5})) due to the t^{alpha-1} solution singularity.
"""

from __future__ import annotations

import json
import math
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from typing import Any

DOI = "10.1007/s11071-021-07158-9"


def fetch_json(url: str, timeout: float = 15.0) -> dict[str, Any]:
    req = urllib.request.Request(
        url, headers={"User-Agent": "unsolved-science-spec-audit/1.0"}
    )
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return json.loads(resp.read().decode("utf-8"))


def fetch_live_metadata() -> dict[str, Any]:
    cr = fetch_json(f"https://api.crossref.org/works/{DOI}")["message"]
    oa = fetch_json(f"https://api.openalex.org/works/https://doi.org/{DOI}")

    query = urllib.parse.urlencode(
        {
            "search_query": 'all:"fractional calculus" AND all:"Mittag-Leffler"',
            "start": 0,
            "max_results": 2,
            "sortBy": "relevance",
        }
    )
    arxiv_hits: list[dict[str, str]] = []
    try:
        req = urllib.request.Request(
            f"https://export.arxiv.org/api/query?{query}",
            headers={"User-Agent": "unsolved-science-spec-audit/1.0"},
        )
        with urllib.request.urlopen(req, timeout=15.0) as resp:
            xml_data = resp.read().decode("utf-8")
        root = ET.fromstring(xml_data)
        ns = {"atom": "http://www.w3.org/2005/Atom"}
        arxiv_hits = [
            {
                "id": (e.findtext("atom:id", "", ns) or "").strip(),
                "title": " ".join((e.findtext("atom:title", "", ns) or "").split()),
            }
            for e in root.findall("atom:entry", ns)
        ]
    except Exception as exc:
        arxiv_hits = [{"error": str(exc)}]

    return {
        "crossref": {
            "title": cr.get("title", [""])[0],
            "journal": cr.get("container-title", [""])[0],
            "published_parts": cr.get("published", {}).get("date-parts", [[]])[0],
            "type": cr.get("type"),
            "is_referenced_by_count": cr.get("is-referenced-by-count"),
        },
        "openalex": {
            "id": oa.get("id"),
            "type": oa.get("type"),
            "cited_by_count": oa.get("cited_by_count"),
            "topics": [
                {
                    "id": t.get("id", "").rsplit("/", 1)[-1],
                    "name": t.get("display_name"),
                    "subfield": t.get("subfield", {}).get("display_name"),
                }
                for t in oa.get("topics", [])[:3]
            ],
        },
        "arxiv_related": arxiv_hits,
    }


def exact_operator_and_leibniz_audit() -> dict[str, Any]:
    """Exact comparison at alpha=1/2, t=9.0."""
    t = 9.0
    # Caputo D^{1/2}(t^2) = Gamma(3)/Gamma(5/2) * t^{3/2} = 8/(3*sqrt(pi)) * t^{3/2}
    caputo_t2 = (8.0 / (3.0 * math.sqrt(math.pi))) * (t**1.5)
    # Naive Leibniz: 2*t * Caputo D^{1/2}(t) = 2*t * (2*sqrt(t/pi))
    naive_leibniz_t2 = 2.0 * t * (2.0 * math.sqrt(t / math.pi))
    # Caputo vs Caputo-Fabrizio on f(t)=t at alpha=1/2, M(1/2)=1
    caputo_t = 2.0 * math.sqrt(t / math.pi)
    caputo_fabrizio_t = 2.0 * (1.0 - math.exp(-t))
    return {
        "t": t,
        "alpha": 0.5,
        "exact_caputo_half_t2": round(caputo_t2, 6),
        "naive_leibniz_half_t2": round(naive_leibniz_t2, 6),
        "leibniz_to_exact_ratio": round(naive_leibniz_t2 / caputo_t2, 6),
        "caputo_half_of_t_at_t9": round(caputo_t, 6),
        "caputo_fabrizio_half_of_t_at_t9": round(caputo_fabrizio_t, 6),
    }


def exact_ml_half(t: float) -> float:
    """Exact E_{0.5}(-sqrt(t)) = exp(t) * erfc(sqrt(t)), using asymptotic for large t."""
    if t <= 25.0:
        return math.exp(t) * math.erfc(math.sqrt(t))
    # Asymptotic series if needed
    return 1.0 / math.sqrt(math.pi * t)


def l1_caputo_solve(
    t_end: float, dt: float, alpha: float = 0.5, mem_window: int | None = None
) -> float:
    """L1 scheme for Caputo D^alpha y(t) = -y(t), y(0) = 1."""
    n = int(round(t_end / dt))
    gamma_2_a = math.gamma(2.0 - alpha)
    scale = (dt**alpha) * gamma_2_a
    # Precompute weights b_k = (k+1)^{1-a} - k^{1-a}
    b = [(k + 1) ** (1.0 - alpha) - k ** (1.0 - alpha) for k in range(n + 1)]
    y = [1.0] + [0.0] * n
    for m in range(1, n + 1):
        start_j = 0 if mem_window is None else max(0, m - mem_window)
        hist_sum = 0.0
        for j in range(start_j, m):
            w = b[m - 1 - j] - b[m - j] if j > 0 else b[m - 1]
            if j == 0:
                # Standard L1 form: sum_{j=0}^{m-1} b_{m-1-j} (y_{j+1} - y_j)
                pass
        # Explicit standard L1 recurrence:
        # b_0 * y_m + sum_{j=1}^{m-1} (b_{m-j} - b_{m-j-1}) y_j - b_{m-1} y_0 = -scale * y_m
        # (Wait: with truncated window W, terms with j < m - W are dropped)
        rhs = 0.0
        if start_j == 0:
            rhs += b[m - 1] * y[0]
        for j in range(max(1, start_j), m):
            rhs += (b[m - 1 - j] - b[m - j]) * y[j]
        y[m] = rhs / (b[0] + scale)
    return y[n]


def fde_memory_and_convergence_audit() -> dict[str, Any]:
    """Audit short-memory tail collapse at t=20 and O(dt^{0.5}) uniform-grid order."""
    exact_20 = exact_ml_half(20.0)
    full_20 = l1_caputo_solve(20.0, dt=0.05, mem_window=None)
    trunc20_20 = l1_caputo_solve(20.0, dt=0.05, mem_window=20)
    exp_neg20 = math.exp(-20.0)

    # Uniform-grid error at t=1.0 across dt = 0.1, 0.05, 0.025
    exact_1 = exact_ml_half(1.0)
    errs = []
    for dt in (0.1, 0.05, 0.025):
        approx = l1_caputo_solve(1.0, dt=dt, mem_window=None)
        errs.append(abs(approx - exact_1))
    order_1 = math.log2(errs[0] / errs[1])
    order_2 = math.log2(errs[1] / errs[2])

    return {
        "t_20_exact_mittag_leffler": round(exact_20, 6),
        "t_20_full_memory_l1_dt0_05": round(full_20, 6),
        "t_20_truncated_w20_l1_dt0_05": round(trunc20_20, 6),
        "t_20_classical_exp_minus_20": float(f"{exp_neg20:.3e}"),
        "t_1_exact_mittag_leffler": round(exact_1, 6),
        "t_1_l1_errors_dt_01_005_0025": [float(f"{e:.3e}") for e in errs],
        "observed_l1_convergence_orders": [round(order_1, 3), round(order_2, 3)],
    }


def main() -> None:
    report = {
        "problem_id": "FORM-20033",
        "doi": DOI,
        "live_metadata": fetch_live_metadata(),
        "exact_operator_and_leibniz_audit": exact_operator_and_leibniz_audit(),
        "fde_memory_and_convergence_audit": fde_memory_and_convergence_audit(),
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()