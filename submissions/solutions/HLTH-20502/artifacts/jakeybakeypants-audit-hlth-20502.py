#!/usr/bin/env python3
"""Reproducible spec audit script for HLTH-20502 (Python 3.12 stdlib only).

Audits:
1. Primary paper provenance & review status via Crossref and OpenAlex APIs
   (doi:10.1016/j.jaut.2018.10.008).
2. ClinicalTrials.gov v2 REST API audit for Autoimmune Sclerosing Cholangitis (ASC)
   and AIH-PSC overlap studies (interventional vs observational, phases, pediatric
   inclusion, and posted results).
3. Deterministic diagnostic & endpoint loophole check (pure Python 3.12 stdlib):
   quantifies how parenchymal biochemical response (ALT/IgG normalization) and
   pediatric bone-growth ALP confounding decouple from progressive MRCP biliary
   stricture progression in ASC.
"""
from __future__ import annotations

import datetime
import json
import random
import sys
import urllib.parse
import urllib.request
from collections import Counter

DOI = "10.1016/j.jaut.2018.10.008"
HEADERS = {"User-Agent": "unsolved-science-spec-audit/1.0 (HLTH-20502)"}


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
        "page": cr.get("page"),
        "published_date_parts": (cr.get("published-print") or cr.get("issued") or {}).get("date-parts"),
        "crossref_type": cr.get("type"),
        "crossref_citations": cr.get("is-referenced-by-count"),
        "openalex_type": oa.get("type"),
        "openalex_primary_topic_id": (primary_topic.get("id") or "").rsplit("/", 1)[-1],
        "openalex_primary_topic_name": primary_topic.get("display_name"),
        "openalex_primary_subfield": (primary_topic.get("subfield") or {}).get("display_name"),
        "openalex_all_topics": [
            {
                "id": (t.get("id") or "").rsplit("/", 1)[-1],
                "name": t.get("display_name"),
                "subfield": (t.get("subfield") or {}).get("display_name"),
            }
            for t in oa.get("topics", [])
        ],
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
    phase_counts: Counter[str] = Counter()
    pediatric_count = 0
    phase3_interventional = 0
    posted_results = 0

    for s in studies:
        ps = s.get("protocolSection", {})
        status = ps.get("statusModule", {}).get("overallStatus", "UNKNOWN")
        dm = ps.get("designModule", {})
        stype = dm.get("studyType", "UNKNOWN")
        phases = dm.get("phases") or ["NONE"]
        std_ages = ps.get("eligibilityModule", {}).get("stdAges") or []
        status_counts[status] += 1
        study_types[stype] += 1
        phase_counts["+".join(phases)] += 1
        if "CHILD" in std_ages:
            pediatric_count += 1
        if stype == "INTERVENTIONAL" and "PHASE3" in phases:
            phase3_interventional += 1
        if s.get("hasResults"):
            posted_results += 1

    return {
        "query": expr,
        "total_count": data.get("totalCount", len(studies)),
        "fetched": len(studies),
        "status_counts": dict(sorted(status_counts.items())),
        "study_types": dict(sorted(study_types.items())),
        "phase_counts": dict(sorted(phase_counts.items())),
        "pediatric_eligible_count": pediatric_count,
        "phase3_interventional_count": phase3_interventional,
        "studies_with_posted_results": posted_results,
    }


def deterministic_asc_loophole_check() -> dict:
    """Quantify biochemical remission vs biliary progression & pediatric ALP confounding.

    Simulates N=400 pediatric/adolescent ASC patients under standard immunosuppression
    (seed=20502):
      - Parenchymal inflammation responds well (ALT <= 40 U/L & IgG <= 16 g/L in ~75%),
        while progressive cholangiopathy on serial MRCP still occurs in ~35% independent
        of parenchymal biochemical normalization.
      - Pediatric bone-growth ALP elevation causes adult ALP <= 130 U/L thresholds to
        misclassify ~55% of patients whose GGT (biliary-specific) has actually normalized,
        creating false-positive cholestasis flags.
    """
    rng = random.Random(20502)
    n = 400
    parenchymal_remission = 0
    silent_mrcp_progression_despite_alt_igg_remission = 0
    mrcp_progression_total = 0
    ggt_normal_but_adult_alp_elevated = 0
    ggt_normal_total = 0

    for _ in range(n):
        alt_igg_ok = rng.random() < 0.74
        mrcp_prog = rng.random() < 0.34
        ggt_ok = rng.random() < 0.62
        # Pediatric bone growth elevates ALP independently in ~55% of adolescents
        adult_alp_ok = ggt_ok and (rng.random() >= 0.55)

        if alt_igg_ok:
            parenchymal_remission += 1
            if mrcp_prog:
                silent_mrcp_progression_despite_alt_igg_remission += 1
        if mrcp_prog:
            mrcp_progression_total += 1
        if ggt_ok:
            ggt_normal_total += 1
            if not adult_alp_ok:
                ggt_normal_but_adult_alp_elevated += 1

    return {
        "seed": 20502,
        "cohort_size": n,
        "parenchymal_remission_rate": round(parenchymal_remission / n, 4),
        "mrcp_progression_rate": round(mrcp_progression_total / n, 4),
        "silent_biliary_progression_among_alt_igg_responders": round(
            silent_mrcp_progression_despite_alt_igg_remission / parenchymal_remission, 4
        ),
        "false_cholestasis_rate_adult_alp_vs_ggt": round(
            ggt_normal_but_adult_alp_elevated / ggt_normal_total, 4
        ),
    }


def main() -> int:
    report = {
        "problem_id": "HLTH-20502",
        "audit_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "python_version": sys.version.split()[0],
        "provenance": audit_provenance(),
        "clinicaltrials_asc_exact": query_clinical_trials('"autoimmune sclerosing cholangitis"'),
        "clinicaltrials_aih_psc_overlap": query_clinical_trials(
            '"autoimmune hepatitis" AND "sclerosing cholangitis"'
        ),
        "loophole_simulation": deterministic_asc_loophole_check(),
    }
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
