#!/usr/bin/env python3.12
"""Empirical spec_audit for HLTH-20529 (Radiation-Induced Non-Targeted Effects)."""

from __future__ import annotations

import json
import math
import random
import statistics
import urllib.parse
import urllib.request
from collections import Counter

DOI = "10.1093/rpd/ncv155"
SEED = 20529


def fetch_json(url: str, timeout: int = 20) -> dict:
    headers = {"User-Agent": "HLTH-20529-spec-audit/1.0 (mailto:audit@unsolved-science.org)"}
    req = urllib.request.Request(url, headers=headers)
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return json.loads(resp.read().decode("utf-8"))


def audit_bibliography_and_openalex() -> dict:
    cr = fetch_json(f"https://api.crossref.org/works/{DOI}")["message"]
    oa = fetch_json(f"https://api.openalex.org/works/https://doi.org/{DOI}")
    primary_topic = oa.get("primary_topic") or {}
    counts_by_year = oa.get("counts_by_year") or []
    post_2015_cites = sum(
        c.get("cited_by_count", 0) for c in counts_by_year if (c.get("year") or 0) > 2015
    )

    return {
        "doi": DOI,
        "crossref_title": (cr.get("title") or [""])[0],
        "crossref_journal": (cr.get("container-title") or [""])[0],
        "crossref_volume": cr.get("volume"),
        "crossref_issue": cr.get("issue"),
        "crossref_pages": cr.get("page"),
        "crossref_published_year": (cr.get("published", {}).get("date-parts", [[None]])[0][0]),
        "crossref_is_referenced_by_count": cr.get("is-referenced-by-count"),
        "openalex_type": oa.get("type"),
        "openalex_cited_by_count": oa.get("cited_by_count"),
        "openalex_post_2015_cited_by_count": post_2015_cites,
        "openalex_referenced_works_count": oa.get("referenced_works_count"),
        "openalex_primary_topic": primary_topic.get("display_name"),
        "openalex_subfield": (primary_topic.get("subfield") or {}).get("display_name"),
    }


def fetch_ctgov_abscopal_bystander() -> dict:
    params = urllib.parse.urlencode(
        {
            "query.term": '("abscopal" OR "bystander effect" OR "non-targeted") AND ("radiation" OR "radiotherapy")',
            "countTotal": "true",
            "pageSize": 100,
        }
    )
    data = fetch_json(f"https://clinicaltrials.gov/api/v2/studies?{params}")
    studies = data.get("studies", [])
    statuses = Counter()
    phases = Counter()
    results_posted = 0
    post_2015_started = 0
    immunotherapy_combo = 0
    sample_ncts = []
    for st in studies:
        p = st.get("protocolSection", {})
        idm = p.get("identificationModule", {})
        stm = p.get("statusModule", {})
        dsm = p.get("designModule", {})
        txt = json.dumps(p).lower()
        statuses[stm.get("overallStatus", "UNKNOWN")] += 1
        ph_list = dsm.get("phases") or ["NA"]
        for ph in ph_list:
            phases[ph] += 1
        if st.get("hasResults"):
            results_posted += 1
        start_date = (stm.get("startDateStruct") or {}).get("date", "")
        if start_date > "2015-05":
            post_2015_started += 1
        if any(k in txt for k in ("pembrolizumab", "nivolumab", "ipilimumab", "atezolizumab", "durvalumab", "pd-1", "pd-l1", "checkpoint", "immunotherapy")):
            immunotherapy_combo += 1
        if len(sample_ncts) < 5:
            sample_ncts.append(
                {
                    "nct_id": idm.get("nctId"),
                    "status": stm.get("overallStatus"),
                    "phases": ph_list,
                    "start_date": start_date,
                    "has_results": bool(st.get("hasResults")),
                }
            )
    return {
        "total_count": data.get("totalCount", len(studies)),
        "fetched_count": len(studies),
        "results_posted": results_posted,
        "post_2015_05_started_in_sample": post_2015_started,
        "immunotherapy_combo_in_sample": immunotherapy_combo,
        "statuses": dict(statuses.most_common()),
        "phases": dict(phases.most_common()),
        "sample_ncts": sample_ncts,
    }


def simulate_nte_loopholes(n_per_arm: int = 300) -> dict:
    """Quantify (1) low-dose NTE saturation vs LNT extrapolation error and (2) scatter-dose artifact leakage."""
    rng = random.Random(SEED)

    # 1. Dose-response bias: True damage/micronuclei yield = LQ direct + saturating NTE
    #    Y_true(D) = 0.02 + 0.14*D + 0.03*D^2 + 0.18*(1 - exp(-D/0.06))
    def true_mean(d: float) -> float:
        return 0.02 + 0.14 * d + 0.03 * (d ** 2) + 0.18 * (1.0 - math.exp(-d / 0.06))

    high_doses = [0.0, 1.0, 2.0, 4.0]
    low_doses = [0.02, 0.05, 0.10, 0.25]

    # Fit simple LNT slope y = y0 + k*D purely on high-dose points (0, 1, 2, 4 Gy)
    xs, ys = [], []
    for d in high_doses:
        for _ in range(n_per_arm):
            xs.append(d)
            ys.append(true_mean(d) + rng.gauss(0.0, 0.03))
    mx, my = statistics.mean(xs), statistics.mean(ys)
    slope_lnt = sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sum((x - mx) ** 2 for x in xs)
    intercept_lnt = my - slope_lnt * mx

    # Evaluate LNT baseline vs True saturating NTE at low doses (0.02-0.25 Gy)
    low_abs_errors_lnt = []
    rel_underestimates = []
    for d in low_doses:
        pred_lnt = intercept_lnt + slope_lnt * d
        obs_true = true_mean(d)
        # Excess above background (0.02)
        excess_pred = max(0.0, pred_lnt - 0.02)
        excess_true = obs_true - 0.02
        low_abs_errors_lnt.append(abs(obs_true - pred_lnt))
        rel_underestimates.append((excess_true - excess_pred) / excess_true)

    # 2. Scatter-dose leakage artifact in broad-beam vs single-cell microbeam bystander assays
    # True sham bystander background excess = 0.00; broad-beam 2% scatter on 2 Gy = 0.04 Gy direct hit
    scatter_dose = 0.04
    sham_bystander = [0.02 + rng.gauss(0.0, 0.025) for _ in range(n_per_arm)]
    broadbeam_scatter_only = [true_mean(scatter_dose) + rng.gauss(0.0, 0.025) for _ in range(n_per_arm)]
    pos_thresh = 0.06
    sham_fp_rate = sum(1 for v in sham_bystander if v > pos_thresh) / n_per_arm
    scatter_fp_rate = sum(1 for v in broadbeam_scatter_only if v > pos_thresh) / n_per_arm

    return {
        "seed": SEED,
        "n_per_dose_arm": n_per_arm,
        "high_dose_fitted_lnt_slope": round(slope_lnt, 4),
        "high_dose_fitted_lnt_intercept": round(intercept_lnt, 4),
        "low_dose_mean_abs_error_lnt_vs_nte": round(statistics.mean(low_abs_errors_lnt), 4),
        "low_dose_excess_underestimation_at_0_05gy": round(rel_underestimates[1], 4),
        "true_yield_at_0_05gy": round(true_mean(0.05), 4),
        "lnt_pred_at_0_05gy": round(intercept_lnt + slope_lnt * 0.05, 4),
        "sham_zero_scatter_fp_rate_gt_0_06": round(sham_fp_rate, 4),
        "broadbeam_2pct_scatter_apparent_bystander_rate_gt_0_06": round(scatter_fp_rate, 4),
        "scatter_artifact_inflation_ratio": round(scatter_fp_rate / max(sham_fp_rate, 1e-6), 2),
    }


def main() -> None:
    report = {
        "bibliography_and_openalex": audit_bibliography_and_openalex(),
        "clinicaltrials_abscopal_bystander": fetch_ctgov_abscopal_bystander(),
        "simulation": simulate_nte_loopholes(),
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
