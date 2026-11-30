#!/usr/bin/env python3
"""Reproducible spec audit script for HLTH-20523 (Python 3.12 stdlib only).

Audits:
1. Primary paper provenance, 2019 conference-consensus/terminology genre,
   and Hematology subfield alignment via Crossref and OpenAlex APIs
   (doi:10.1097/hs9.0000000000000536).
2. ClinicalTrials.gov v2 REST API audit of precision-medicine / master-protocol
   hematologic malignancy trials (randomized vs non-randomized, Phase 3 counts,
   termination/withdrawal, and posted results).
3. Deterministic NGS turnaround-time (TAT) selection bias & prognostic-vs-
   predictive confounding check (pure Python 3.12 stdlib): quantifies how
   excluding rapid-progressors during a 7-14 day NGS wait artificially inflates
   apparent OS/CR without true treatment-by-biomarker interaction.
"""
from __future__ import annotations

import datetime
import json
import random
import sys
import urllib.parse
import urllib.request
from collections import Counter

DOI = "10.1097/hs9.0000000000000536"
HEADERS = {"User-Agent": "unsolved-science-audit/1.0 (HLTH-20523)"}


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
        "authors_count": len(authors),
        "first_authors": authors[:4],
        "journal": (cr.get("container-title") or [None])[0],
        "volume": cr.get("volume"),
        "issue": cr.get("issue"),
        "page": cr.get("page"),
        "published_date_parts": (cr.get("published-print") or cr.get("issued") or {}).get("date-parts"),
        "crossref_type": cr.get("type"),
        "crossref_citations": cr.get("is-referenced-by-count"),
        "openalex_type": oa.get("type"),
        "openalex_primary_topic_id": (primary_topic.get("id") or "").rsplit("/", 1)[-1],
        "openalex_primary_topic_name": primary_topic.get("display_name"),
        "openalex_primary_topic_score": round(float(primary_topic.get("score") or 0.0), 4),
        "openalex_primary_subfield": (primary_topic.get("subfield") or {}).get("display_name"),
        "openalex_all_subfields": [
            (t.get("subfield") or {}).get("display_name") for t in oa.get("topics", [])
        ],
        "openalex_cited_by_count": oa.get("cited_by_count"),
    }


def audit_clinical_trials() -> dict:
    expr = '("precision medicine" OR "umbrella trial" OR "master protocol") AND ("acute myeloid leukemia" OR "myelodysplastic" OR "hematologic" OR "lymphoma" OR "multiple myeloma")'
    url = (
        "https://clinicaltrials.gov/api/v2/studies?query.term="
        + urllib.parse.quote(expr)
        + "&pageSize=100&countTotal=true"
    )
    data = fetch_json(url)
    studies = data.get("studies", [])
    status_counts: Counter[str] = Counter()
    phase_counts: Counter[str] = Counter()
    randomized_count = 0
    posted_results = 0
    for s in studies:
        ps = s.get("protocolSection", {})
        status = ps.get("statusModule", {}).get("overallStatus", "UNKNOWN")
        dm = ps.get("designModule", {})
        phases = dm.get("phases") or ["NONE"]
        alloc = (dm.get("designInfo") or {}).get("allocation", "")
        status_counts[status] += 1
        phase_counts["+".join(phases)] += 1
        if alloc == "RANDOMIZED":
            randomized_count += 1
        if s.get("hasResults"):
            posted_results += 1
    return {
        "query": expr,
        "total_count": data.get("totalCount", len(studies)),
        "fetched": len(studies),
        "status_counts": dict(sorted(status_counts.items())),
        "phase_counts": dict(sorted(phase_counts.items())),
        "randomized_trials_in_page": randomized_count,
        "studies_with_posted_results_in_page": posted_results,
    }


def deterministic_tat_and_enrichment_bias_check() -> dict:
    """Quantify NGS turnaround-time (TAT) immortal-time & selection bias.

    Simulates N=500 newly diagnosed AML patients (seed=20523) where true
    precision-matched therapy has ZERO incremental CR/1-yr-OS benefit over SoC:
      - 28% of patients present with proliferative/hyperleukocytic AML needing
        immediate therapy (low 1-yr survival 30%) and drop out before a 10-day
        NGS/ex-vivo drug-screen returns.
      - The 72% who survive the 10-day wait and receive 'precision-assigned'
        therapy appear to have higher 1-yr OS than unselected ITT all-comers
        solely due to wait-time survivorship / baseline indolence selection!
    """
    rng = random.Random(20523)
    n = 500
    all_surv = 0
    tat_survivors_surv = 0
    tat_survivors_n = 0
    urgent_early_drop_surv = 0
    urgent_early_drop_n = 0

    for _ in range(n):
        urgent_high_risk = rng.random() < 0.28
        surv_1yr = 1 if rng.random() < (0.28 if urgent_high_risk else 0.62) else 0
        all_surv += surv_1yr
        if urgent_high_risk:
            urgent_early_drop_n += 1
            urgent_early_drop_surv += surv_1yr
        else:
            tat_survivors_n += 1
            tat_survivors_surv += surv_1yr

    return {
        "seed": 20523,
        "cohort_size": n,
        "true_precision_treatment_increment": 0.0,
        "unselected_itt_1yr_os": round(all_surv / n, 4),
        "ngs_tat_completers_1yr_os": round(tat_survivors_surv / tat_survivors_n, 4),
        "excluded_urgent_aml_1yr_os": round(urgent_early_drop_surv / urgent_early_drop_n, 4),
        "spurious_tat_os_inflation_pct_pts": round(
            100.0 * (tat_survivors_surv / tat_survivors_n - all_surv / n), 2
        ),
    }


def main() -> int:
    report = {
        "problem_id": "HLTH-20523",
        "audit_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "python_version": sys.version.split()[0],
        "provenance": audit_provenance(),
        "clinicaltrials_precision_hematology": audit_clinical_trials(),
        "loophole_simulation": deterministic_tat_and_enrichment_bias_check(),
    }
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
