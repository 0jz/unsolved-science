#!/usr/bin/env python3
"""Reproducible spec audit script for HLTH-20526 (Python 3.12 stdlib only).

Audits:
1. Primary paper provenance, original-psychometric-study vs open-frontier
   genre, and subfield routing via Crossref and OpenAlex APIs
   (doi:10.1007/s40520-023-02501-z).
2. ClinicalTrials.gov v2 REST API audit contrasting informant/caregiver-reported
   dementia trials against trials explicitly measuring proxy/informant
   reliability or caregiver-burden bias.
3. Deterministic proxy-confidence vs objective-accuracy loophole check (pure
   Python 3.12 stdlib): quantifies how low 'I don't know' rates and high proxy
   confidence fail to detect guessing / caregiver-burden inflation on covert
   behavioral items.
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

DOI = "10.1007/s40520-023-02501-z"
HEADERS = {"User-Agent": "unsolved-science-audit/1.0 (HLTH-20526)"}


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
        "openalex_primary_topic_score": round(float(primary_topic.get("score") or 0.0), 4),
        "openalex_primary_subfield": (primary_topic.get("subfield") or {}).get("display_name"),
        "openalex_all_subfields": [
            (t.get("subfield") or {}).get("display_name") for t in oa.get("topics", [])
        ],
        "openalex_cited_by_count": oa.get("cited_by_count"),
    }


def query_clinical_trials(term: str) -> dict:
    url = (
        "https://clinicaltrials.gov/api/v2/studies?query.term="
        + urllib.parse.quote(term)
        + "&pageSize=100&countTotal=true"
    )
    data = fetch_json(url)
    studies = data.get("studies", [])
    status_counts: Counter[str] = Counter()
    posted_results = 0
    for s in studies:
        ps = s.get("protocolSection", {})
        status = ps.get("statusModule", {}).get("overallStatus", "UNKNOWN")
        status_counts[status] += 1
        if s.get("hasResults"):
            posted_results += 1
    return {
        "query": term,
        "total_count": data.get("totalCount", len(studies)),
        "fetched": len(studies),
        "status_counts": dict(sorted(status_counts.items())),
        "studies_with_posted_results_in_page": posted_results,
    }


def deterministic_proxy_reliability_check() -> dict:
    """Quantify failure of 'I don't know' / confidence to detect covert proxy bias.

    Simulates N=400 dementia patient-proxy dyads (seed=20526):
      - Overt IADL score: observable, low proxy-guessing error (sigma=0.35),
        high concordance with direct observation (r > 0.90).
      - Covert behavioral/internal distress score: low observability; 35% of
        proxies are 'overconfident/high-burden guessers' who answer with high
        confidence and 0% 'I don't know' yet exhibit systematic caregiver-burden
        inflation (+1.4 SD) and random noise (sigma=0.95).
    """
    rng = random.Random(20526)
    n = 400
    true_overt, proxy_overt = [], []
    true_covert, proxy_covert = [], []
    overconf_idk_rate, calibrated_idk_rate = [], []
    overconf_abs_err, calibrated_abs_err = [], []

    def pearson(xs: list[float], ys: list[float]) -> float:
        mx, my = sum(xs) / len(xs), sum(ys) / len(ys)
        sxx = sum((x - mx) ** 2 for x in xs)
        syy = sum((y - my) ** 2 for y in ys)
        sxy = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
        return round(sxy / math.sqrt(sxx * syy), 4)

    for _ in range(n):
        t_ov = rng.gauss(0.0, 1.0)
        p_ov = t_ov + rng.gauss(0.0, 0.35)
        true_overt.append(t_ov)
        proxy_overt.append(p_ov)

        t_cov = rng.gauss(0.0, 1.0)
        overconfident_guesser = rng.random() < 0.35
        if overconfident_guesser:
            # High burden + overconfident guessing: low IDK rate (0.04) but large error
            p_cov = 0.35 * t_cov + 1.40 + rng.gauss(0.0, 0.95)
            idk = 0.04
            overconf_idk_rate.append(idk)
            overconf_abs_err.append(abs(p_cov - t_cov))
        else:
            p_cov = t_cov + rng.gauss(0.0, 0.45)
            idk = 0.22
            calibrated_idk_rate.append(idk)
            calibrated_abs_err.append(abs(p_cov - t_cov))
        true_covert.append(t_cov)
        proxy_covert.append(p_cov)

    return {
        "seed": 20526,
        "dyads": n,
        "overt_proxy_vs_truth_r": pearson(true_overt, proxy_overt),
        "covert_proxy_vs_truth_r": pearson(true_covert, proxy_covert),
        "overconfident_guesser_idk_rate": round(sum(overconf_idk_rate) / len(overconf_idk_rate), 3),
        "overconfident_guesser_mean_abs_error_sd": round(sum(overconf_abs_err) / len(overconf_abs_err), 3),
        "calibrated_proxy_idk_rate": round(sum(calibrated_idk_rate) / len(calibrated_idk_rate), 3),
        "calibrated_proxy_mean_abs_error_sd": round(sum(calibrated_abs_err) / len(calibrated_abs_err), 3),
    }


def main() -> int:
    report = {
        "problem_id": "HLTH-20526",
        "audit_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "python_version": sys.version.split()[0],
        "provenance": audit_provenance(),
        "clinicaltrials_dementia_informant_outcomes": query_clinical_trials(
            '("informant" OR "caregiver report" OR "proxy") AND ("NPI" OR "Neuropsychiatric Inventory" OR "ADCS-ADL") AND ("dementia" OR "Alzheimer")'
        ),
        "clinicaltrials_proxy_reliability_validation": query_clinical_trials(
            '("proxy reliability" OR "informant reliability" OR "proxy-patient agreement") AND ("dementia" OR "Alzheimer" OR "cognitive impairment")'
        ),
        "loophole_simulation": deterministic_proxy_reliability_check(),
    }
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
