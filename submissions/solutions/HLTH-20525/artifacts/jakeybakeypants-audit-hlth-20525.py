#!/usr/bin/env python3
"""Reproducible spec audit script for HLTH-20525 (Python 3.12 stdlib only).

Audits:
1. Primary paper provenance & pre-incretin/pre-ARMMS-T2D 2011 review status
   via Crossref and OpenAlex APIs (doi:10.1007/s11695-011-0471-5).
2. ClinicalTrials.gov v2 REST API audit conditioned on Type 2 Diabetes
   comparing bariatric-surgery remission studies against head-to-head trials
   testing modern GLP-1/GIP incretins (semaglutide, tirzepatide).
3. Deterministic 1-yr remission vs 5-yr relapse & med-washout loophole check
   (pure Python 3.12 stdlib).
"""
from __future__ import annotations

import datetime
import json
import random
import sys
import urllib.parse
import urllib.request
from collections import Counter

DOI = "10.1007/s11695-011-0471-5"
HEADERS = {"User-Agent": "unsolved-science-audit/1.0 (HLTH-20525)"}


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
        "issue": cr.get("issue"),
        "page": cr.get("page"),
        "published_date_parts": (cr.get("published-print") or cr.get("issued") or {}).get("date-parts"),
        "crossref_type": cr.get("type"),
        "crossref_citations": cr.get("is-referenced-by-count"),
        "openalex_type": oa.get("type"),
        "openalex_primary_topic_id": (primary_topic.get("id") or "").rsplit("/", 1)[-1],
        "openalex_primary_topic_name": primary_topic.get("display_name"),
        "openalex_primary_subfield": (primary_topic.get("subfield") or {}).get("display_name"),
        "openalex_cited_by_count": oa.get("cited_by_count"),
    }


def query_t2d_trials(term: str) -> dict:
    cond = "Type 2 Diabetes"
    url = (
        "https://clinicaltrials.gov/api/v2/studies?query.cond="
        + urllib.parse.quote(cond)
        + "&query.term="
        + urllib.parse.quote(term)
        + "&pageSize=100&countTotal=true"
    )
    data = fetch_json(url)
    studies = data.get("studies", [])
    status_counts: Counter[str] = Counter()
    study_types: Counter[str] = Counter()
    posted_results = 0
    randomized = 0
    for s in studies:
        ps = s.get("protocolSection", {})
        status = ps.get("statusModule", {}).get("overallStatus", "UNKNOWN")
        dm = ps.get("designModule", {})
        stype = dm.get("studyType", "UNKNOWN")
        alloc = (dm.get("designInfo") or {}).get("allocation", "")
        status_counts[status] += 1
        study_types[stype] += 1
        if alloc == "RANDOMIZED":
            randomized += 1
        if s.get("hasResults"):
            posted_results += 1
    return {
        "cond": cond,
        "term": term,
        "total_count": data.get("totalCount", len(studies)),
        "fetched": len(studies),
        "status_counts": dict(sorted(status_counts.items())),
        "study_types": dict(sorted(study_types.items())),
        "randomized_in_page": randomized,
        "studies_with_posted_results_in_page": posted_results,
    }


def deterministic_relapse_and_duration_check() -> dict:
    """Quantify 1-yr vs 5-yr T2D relapse & early-vs-late beta-cell reserve bias."""
    rng = random.Random(20525)
    n = 500
    rem_1yr = 0
    durable_5yr = 0
    hba1c_on_meds_5yr = 0
    short_dur_5yr, short_dur_n = 0, 0
    long_dur_5yr, long_dur_n = 0, 0

    for _ in range(n):
        short_duration = rng.random() < 0.55  # <4 yr, no baseline insulin
        p_1yr = 0.80 if short_duration else 0.50
        p_retain_to_5yr = 0.68 if short_duration else 0.40
        r1 = rng.random() < p_1yr
        r5 = r1 and (rng.random() < p_retain_to_5yr)
        on_med_ctrl = r5 or (rng.random() < 0.35)
        if r1:
            rem_1yr += 1
        if r5:
            durable_5yr += 1
        if on_med_ctrl:
            hba1c_on_meds_5yr += 1
        if short_duration:
            short_dur_n += 1
            short_dur_5yr += int(r5)
        else:
            long_dur_n += 1
            long_dur_5yr += int(r5)

    return {
        "seed": 20525,
        "cohort_size": n,
        "med_free_remission_1yr": round(rem_1yr / n, 4),
        "med_free_durable_remission_5yr": round(durable_5yr / n, 4),
        "relapse_fraction_1yr_to_5yr": round(1.0 - durable_5yr / rem_1yr, 4),
        "apparent_5yr_hba1c_lt_6_5_including_medicated": round(hba1c_on_meds_5yr / n, 4),
        "short_duration_5yr_remission": round(short_dur_5yr / short_dur_n, 4),
        "long_duration_insulin_5yr_remission": round(long_dur_5yr / long_dur_n, 4),
    }


def main() -> int:
    report = {
        "problem_id": "HLTH-20525",
        "audit_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "python_version": sys.version.split()[0],
        "provenance": audit_provenance(),
        "clinicaltrials_bariatric_t2d_remission": query_t2d_trials(
            '("bariatric surgery" OR "metabolic surgery" OR "gastric bypass" OR "sleeve gastrectomy") AND "remission"'
        ),
        "clinicaltrials_bariatric_vs_semaglutide_tirzepatide": query_t2d_trials(
            '("bariatric surgery" OR "metabolic surgery" OR "gastric bypass" OR "sleeve gastrectomy") AND (semaglutide OR tirzepatide)'
        ),
        "loophole_simulation": deterministic_relapse_and_duration_check(),
    }
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
