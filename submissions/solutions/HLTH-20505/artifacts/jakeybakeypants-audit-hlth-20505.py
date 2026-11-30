#!/usr/bin/env python3
"""Reproducible spec audit script for HLTH-20505 (Python 3.12 stdlib only).

Audits:
1. Primary paper provenance & review status via Crossref and OpenAlex APIs
   (doi:10.1016/j.yhbeh.2021.105101).
2. ClinicalTrials.gov v2 REST API audit of registered studies on pubertal timing
   and family/psychosocial antecedents.
3. Deterministic passive gene-environment correlation (rGE) confounding check
   (pure Python 3.12 stdlib): proves how a naive singleton cohort creates a
   statistically significant false environmental effect (true beta_env = 0.0)
   purely via shared parent-offspring genetics, whereas an adoptive or
   MZ-discordant design recovers the true null environmental effect.
"""
from __future__ import annotations

import datetime
import json
import math
import random
import sys
import urllib.parse
import urllib.request
from collections import Counter

DOI = "10.1016/j.yhbeh.2021.105101"
HEADERS = {"User-Agent": "unsolved-science-spec-audit/1.0 (HLTH-20505)"}


def fetch_json(url: str) -> dict:
    req = urllib.request.Request(url, headers=HEADERS)
    with urllib.request.urlopen(req, timeout=25) as resp:
        return json.loads(resp.read().decode("utf-8"))


def audit_provenance() -> dict:
    cr = fetch_json(f"https://api.crossref.org/works/{urllib.parse.quote(DOI)}")["message"]
    oa = fetch_json(f"https://api.openalex.org/works/https://doi.org/{DOI}")

    authors = [f"{a.get('given', '')} {a.get('family', '')}".strip() for a in cr.get("author", [])]
    primary_topic = oa.get("primary_topic") or {}
    return {
        "doi": DOI,
        "title": (cr.get("title") or [None])[0],
        "authors": authors,
        "journal": (cr.get("container-title") or [None])[0],
        "volume": cr.get("volume"),
        "article_number": cr.get("article-number"),
        "published_date_parts": (cr.get("published-print") or cr.get("issued") or {}).get("date-parts"),
        "crossref_type": cr.get("type"),
        "crossref_citations": cr.get("is-referenced-by-count"),
        "openalex_type": oa.get("type"),
        "openalex_primary_topic_id": (primary_topic.get("id") or "").rsplit("/", 1)[-1],
        "openalex_primary_topic_name": primary_topic.get("display_name"),
        "openalex_primary_subfield": (primary_topic.get("subfield") or {}).get("display_name"),
        "openalex_cited_by_count": oa.get("cited_by_count"),
    }


def query_clinical_trials(expr: str) -> dict:
    url = (
        "https://clinicaltrials.gov/api/v2/studies?query.term="
        + urllib.parse.quote(expr)
        + "&pageSize=100&countTotal=true"
    )
    data = fetch_json(url)
    studies = data.get("studies", [])
    status_counts: Counter[str] = Counter()
    study_types: Counter[str] = Counter()
    posted_results = 0
    for s in studies:
        ps = s.get("protocolSection", {})
        status = ps.get("statusModule", {}).get("overallStatus", "UNKNOWN")
        stype = ps.get("designModule", {}).get("studyType", "UNKNOWN")
        status_counts[status] += 1
        study_types[stype] += 1
        if s.get("hasResults"):
            posted_results += 1
    return {
        "query": expr,
        "total_count": data.get("totalCount", len(studies)),
        "fetched": len(studies),
        "status_counts": dict(sorted(status_counts.items())),
        "study_types": dict(sorted(study_types.items())),
        "studies_with_posted_results": posted_results,
    }


def _ols_slope_and_r(xs: list[float], ys: list[float]) -> tuple[float, float, float]:
    n = len(xs)
    mx = sum(xs) / n
    my = sum(ys) / n
    sxx = sum((x - mx) ** 2 for x in xs)
    syy = sum((y - my) ** 2 for y in ys)
    sxy = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    slope = sxy / sxx
    r = sxy / math.sqrt(sxx * syy)
    t_stat = r * math.sqrt((n - 2) / (1.0 - r * r))
    return round(slope, 4), round(r, 4), round(t_stat, 2)


def deterministic_rge_confounding_check() -> dict:
    """Demonstrate passive gene-environment correlation (rGE) with true beta_env = 0.0.

    - Biological singleton cohort (N=1000): parent shares 50% genetic liability G_p
      (child G_c = 0.5*G_p + G_seg), where family stress E_fam = 0.70*G_p + noise,
      and child pubertal timing Y = -0.80*G_c + 0.0*E_fam + noise (earlier timing).
      Naive OLS of Y on E_fam yields a large spurious effect despite beta_env = 0!
    - Adoptive / genetically unrelated rearing cohort (N=1000): rearing parent G_r
      is independent of child G_c, so OLS recovers ~0.0.
    """
    rng = random.Random(20505)
    n = 1000

    bio_e, bio_y = [], []
    adopt_e, adopt_y = [], []
    for _ in range(n):
        g_parent = rng.gauss(0.0, 1.0)
        g_seg = rng.gauss(0.0, math.sqrt(0.75))
        g_child = 0.5 * g_parent + g_seg
        e_fam = 0.70 * g_parent + rng.gauss(0.0, 0.714)
        y_bio = 12.0 - 0.80 * g_child + 0.0 * e_fam + rng.gauss(0.0, 0.80)
        bio_e.append(e_fam)
        bio_y.append(y_bio)

        g_child_adopt = rng.gauss(0.0, 1.0)
        y_adopt = 12.0 - 0.80 * g_child_adopt + 0.0 * e_fam + rng.gauss(0.0, 0.80)
        adopt_e.append(e_fam)
        adopt_y.append(y_adopt)

    b_bio, r_bio, t_bio = _ols_slope_and_r(bio_e, bio_y)
    b_adp, r_adp, t_adp = _ols_slope_and_r(adopt_e, adopt_y)
    return {
        "seed": 20505,
        "n_per_cohort": n,
        "true_direct_environmental_beta": 0.0,
        "naive_biological_singleton": {"ols_slope_years_per_sd": b_bio, "pearson_r": r_bio, "t_stat": t_bio},
        "genetically_unrelated_adoptive": {"ols_slope_years_per_sd": b_adp, "pearson_r": r_adp, "t_stat": t_adp},
    }


def main() -> int:
    report = {
        "problem_id": "HLTH-20505",
        "audit_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "python_version": sys.version.split()[0],
        "provenance": audit_provenance(),
        "clinicaltrials_pubertal_timing_all": query_clinical_trials('"pubertal timing"'),
        "clinicaltrials_pubertal_timing_family": query_clinical_trials(
            '"pubertal timing" AND ("family" OR "parental" OR "adversity" OR "stress")'
        ),
        "loophole_simulation": deterministic_rge_confounding_check(),
    }
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
