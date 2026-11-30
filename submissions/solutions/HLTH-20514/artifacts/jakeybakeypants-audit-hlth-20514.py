#!/usr/bin/env python3
"""Reproducible spec audit script for HLTH-20514 (Python 3.12 stdlib only).

Audits:
1. Primary paper provenance & Health Informatics / EHR subfield alignment via
   Crossref and OpenAlex APIs (doi:10.1001/jamanetworkopen.2025.34982).
2. ClinicalTrials.gov v2 REST API audit of registered ambient AI scribe /
   ambient documentation studies (interventional vs observational, posted
   results, and blinded clinical-safety endpoints).
3. Deterministic time-saved vs clinical-hallucination/omission tradeoff check
   (pure Python 3.12 stdlib): quantifies how documentation-time-only metrics
   rank an aggressive template/hallucinating scribe #1 despite dangerous
   critical-error rates.
"""
from __future__ import annotations

import datetime
import json
import random
import sys
import urllib.parse
import urllib.request
from collections import Counter

DOI = "10.1001/jamanetworkopen.2025.34982"
HEADERS = {"User-Agent": "unsolved-science-spec-audit/1.0 (HLTH-20514)"}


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
        "openalex_all_subfields": [
            (t.get("subfield") or {}).get("display_name") for t in oa.get("topics", [])
        ],
        "openalex_cited_by_count": oa.get("cited_by_count"),
    }


def audit_clinical_trials() -> dict:
    expr = '("ambient AI" OR "ambient scribe" OR "AI scribe" OR "ambient documentation" OR "ambient listening") AND ("clinical" OR "EHR" OR "documentation" OR "burnout")'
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
    randomized_count = 0
    safety_or_accuracy_primary = 0

    for s in studies:
        ps = s.get("protocolSection", {})
        status = ps.get("statusModule", {}).get("overallStatus", "UNKNOWN")
        dm = ps.get("designModule", {})
        stype = dm.get("studyType", "UNKNOWN")
        alloc = (dm.get("designInfo") or {}).get("allocation", "")
        status_counts[status] += 1
        study_types[stype] += 1
        if s.get("hasResults"):
            posted_results += 1
        if alloc == "RANDOMIZED":
            randomized_count += 1
        prim = " ".join(
            (o.get("measure") or "").lower()
            for o in ps.get("outcomesModule", {}).get("primaryOutcomes", [])
        )
        if any(tok in prim for tok in ("accuracy", "hallucinat", "omission", "error", "safety", "quality")):
            safety_or_accuracy_primary += 1

    return {
        "query": expr,
        "total_count": data.get("totalCount", len(studies)),
        "fetched": len(studies),
        "status_counts": dict(sorted(status_counts.items())),
        "study_types": dict(sorted(study_types.items())),
        "randomized_trials": randomized_count,
        "safety_or_accuracy_primary_outcome": safety_or_accuracy_primary,
        "studies_with_posted_results": posted_results,
    }


def deterministic_time_vs_safety_loophole_check() -> dict:
    """Contrast time-saved-only evaluation vs hallucination/omission/upcoding gates.

    Simulates N=300 clinical encounters across 3 workflows (seed=20514):
      1. Human baseline: 6.5 min/note, 2.0% critical omission, 0.5% fabricated
         unexamined finding, 1.0% upcoding error.
      2. Unchecked template-heavy AI scribe: 1.8 min/note (72% time saved!), yet
         injects 12.0% fabricated unexamined physical-exam text, 6.0% critical
         omissions, and 14.0% E/M upcoding unless clinician review time cancels
         half the speed gain.
      3. Safety-gated AI scribe (confidence-calibrated + provenance-linked):
         3.1 min/note (52% time saved) with <= 1.5% critical error across all axes.
    """
    rng = random.Random(20514)
    n = 300

    def sim(mean_min: float, p_fab: float, p_omit: float, p_upcode: float) -> dict:
        times = [max(0.5, rng.gauss(mean_min, 0.6)) for _ in range(n)]
        fab = sum(1 for _ in range(n) if rng.random() < p_fab)
        omit = sum(1 for _ in range(n) if rng.random() < p_omit)
        up = sum(1 for _ in range(n) if rng.random() < p_upcode)
        any_err = min(n, fab + omit + up)
        return {
            "mean_note_minutes": round(sum(times) / n, 2),
            "fabricated_exam_rate": round(fab / n, 4),
            "critical_omission_rate": round(omit / n, 4),
            "em_upcoding_rate": round(up / n, 4),
            "composite_safety_error_rate": round(any_err / n, 4),
        }

    return {
        "seed": 20514,
        "encounters_per_arm": n,
        "human_baseline": sim(6.5, 0.005, 0.020, 0.010),
        "unchecked_template_ai_scribe": sim(1.8, 0.120, 0.060, 0.140),
        "safety_gated_ai_scribe": sim(3.1, 0.005, 0.010, 0.010),
    }


def main() -> int:
    report = {
        "problem_id": "HLTH-20514",
        "audit_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "python_version": sys.version.split()[0],
        "provenance": audit_provenance(),
        "clinicaltrials_ambient_ai": audit_clinical_trials(),
        "loophole_simulation": deterministic_time_vs_safety_loophole_check(),
    }
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
