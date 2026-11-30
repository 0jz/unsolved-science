#!/usr/bin/env python3
"""Reproducible spec audit script for PHYS-20032 (Time-dependent scheduling).

1. Queries live Crossref and OpenAlex APIs for the target survey article
   (Gawiejnowicz 2020, Journal of Scheduling, DOI 10.1007/s10951-019-00630-w)
   to verify exact metadata, document type, and citation counts.
2. Runs exact combinatorial permutation checks (all 6! = 720 schedules) showing
   why Graham alpha|beta|gamma specification gaps break scheduling benchmarks:
   (a) Proportional deterioration 1 | p_j = b_j * t | C_max is trivially
       order-invariant (every single one of the 720 permutations gives identical
       C_max = t0 * prod(1 + b_j)), whereas general linear deterioration
       1 | p_j = a_j + b_j * t | sum C_j is sequence-dependent and breaks both
       pure-a_j (SPT) and pure-b_j greedy heuristics.
   (b) Unfloored time-dependent learning p_j(t) = a_j - b_j * t turns negative
       after t > a_j / b_j (e.g. t > 50 s for a_j=10, b_j=0.2), letting unpinned
       idle-time insertion achieve arbitrary negative durations.
"""

from __future__ import annotations

import itertools
import json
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


def eval_linear_det(order: tuple[int, ...], jobs: list[tuple[float, float]], t0: float = 1.0) -> tuple[float, float]:
    """Return (C_max, sum C_j) for p_j(t) = a_j + b_j * t starting at t0."""
    t = t0
    sum_c = 0.0
    for idx in order:
        a, b = jobs[idx]
        t = t + a + b * t
        sum_c += t
    return t, sum_c


def main() -> None:
    doi = "10.1007/s10951-019-00630-w"
    print("=== 1. LIVE CROSSREF & OPENALEX METADATA ===")
    cr = fetch_crossref_doi(doi)
    oa = fetch_openalex_doi(doi)
    print(f"Crossref: {cr}")
    print(f"OpenAlex: id={oa['openalex_id']} | type={oa['type']} | cited_by={oa['cited_by_openalex']} | title={oa['title']}")

    print("\n=== 2. EXACT COMBINATORIAL TIME-DEPENDENT SCHEDULING CHECKS ===")
    t0 = 1.0
    # (a) Pure proportional: a_j = 0 -> C_max invariant over all 720 permutations
    b_only = [(0.0, 0.1), (0.0, 0.25), (0.0, 0.4), (0.0, 0.15), (0.0, 0.3), (0.0, 0.2)]
    cmax_prop_vals = [eval_linear_det(p, b_only, t0)[0] for p in itertools.permutations(range(6))]
    prop_cmax_spread = max(cmax_prop_vals) - min(cmax_prop_vals)

    # (b) General affine linear deterioration: p_j(t) = a_j + b_j*t
    jobs = [(1.0, 0.8), (5.0, 0.1), (2.0, 0.6), (8.0, 0.05), (3.0, 0.4), (6.0, 0.15)]
    best_sum_c = float("inf")
    worst_sum_c = 0.0
    best_cmax = float("inf")
    worst_cmax = 0.0
    for perm in itertools.permutations(range(6)):
        cm, sc = eval_linear_det(perm, jobs, t0)
        best_sum_c = min(best_sum_c, sc)
        worst_sum_c = max(worst_sum_c, sc)
        best_cmax = min(best_cmax, cm)
        worst_cmax = max(worst_cmax, cm)

    spt_a_order = tuple(sorted(range(6), key=lambda i: jobs[i][0]))
    rate_b_order = tuple(sorted(range(6), key=lambda i: jobs[i][1]))
    _, spt_sum_c = eval_linear_det(spt_a_order, jobs, t0)
    _, rate_sum_c = eval_linear_det(rate_b_order, jobs, t0)

    # (c) Unfloored linear learning p(t) = 10.0 - 0.2*t at idle wait t=60.0 -> p = -2.0 < 0!
    unfloored_p_at_t60 = 10.0 - 0.2 * 60.0

    print(f"Proportional 1|p_j=b_j*t|C_max across 720 perms: C_max={cmax_prop_vals[0]:.4f}, spread={prop_cmax_spread:.2e} (TRIVIAL!)")
    print(f"Affine 1|p_j=a_j+b_j*t|sum C_j: opt={best_sum_c:.4f}, SPT(a)={spt_sum_c:.4f}, rate(b)={rate_sum_c:.4f}, worst={worst_sum_c:.4f}")
    print(f"Affine 1|p_j=a_j+b_j*t|C_max: opt={best_cmax:.4f} vs worst={worst_cmax:.4f} ({worst_cmax/best_cmax:.2f}x range)")
    print(f"Unfloored learning p(t)=10-0.2*t after idle wait t=60: p(60)={unfloored_p_at_t60:.1f} (NEGATIVE!)")

    summary = {
        "crossref": cr,
        "openalex": oa,
        "proportional_cmax_spread_720perms": prop_cmax_spread,
        "affine_opt_sum_c": round(best_sum_c, 4),
        "affine_spt_a_sum_c": round(spt_sum_c, 4),
        "affine_rate_b_sum_c": round(rate_sum_c, 4),
        "affine_worst_sum_c": round(worst_sum_c, 4),
        "affine_opt_cmax": round(best_cmax, 4),
        "affine_worst_cmax": round(worst_cmax, 4),
        "unfloored_learning_p_at_t60": unfloored_p_at_t60,
    }
    print("\n=== SUMMARY JSON ===")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
