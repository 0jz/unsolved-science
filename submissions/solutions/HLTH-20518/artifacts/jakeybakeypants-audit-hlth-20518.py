#!/usr/bin/env python3
"""Reproducible spec audit script for HLTH-20518 (Python 3.12 stdlib only).

Audits:
1. Primary paper provenance, review status, and publication-year discrepancy
   via Crossref and OpenAlex APIs (doi:10.2741/4009).
2. ClinicalTrials.gov v2 REST API audit conditioned on gastric cancer comparing
   general dietary studies against H. pylori- and salt/nitrosamine-stratified
   studies (interventional Phase 3 counts and posted results).
3. Deterministic FFQ sodium measurement-error & cardia/non-cardia pooling
   loophole check (pure Python 3.12 stdlib): quantifies how uncalibrated FFQ
   noise + pooling H. pylori-negative cardia cases attenuates a true non-cardia
   high-salt Odds Ratio toward null.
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

DOI = "10.2741/4009"
HEADERS = {"User-Agent": "unsolved-science-audit/1.0 (HLTH-20518)"}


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
        "crossref_published_date_parts": (cr.get("published-print") or cr.get("issued") or {}).get("date-parts"),
        "crossref_type": cr.get("type"),
        "crossref_citations": cr.get("is-referenced-by-count"),
        "openalex_type": oa.get("type"),
        "openalex_primary_topic_id": (primary_topic.get("id") or "").rsplit("/", 1)[-1],
        "openalex_primary_topic_name": primary_topic.get("display_name"),
        "openalex_primary_subfield": (primary_topic.get("subfield") or {}).get("display_name"),
        "openalex_cited_by_count": oa.get("cited_by_count"),
    }


def query_gastric_trials(term: str) -> dict:
    cond = "gastric cancer"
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
    phase3_interventional = 0
    posted_results = 0
    for s in studies:
        ps = s.get("protocolSection", {})
        status = ps.get("statusModule", {}).get("overallStatus", "UNKNOWN")
        dm = ps.get("designModule", {})
        stype = dm.get("studyType", "UNKNOWN")
        phases = dm.get("phases") or []
        status_counts[status] += 1
        study_types[stype] += 1
        if stype == "INTERVENTIONAL" and "PHASE3" in phases:
            phase3_interventional += 1
        if s.get("hasResults"):
            posted_results += 1
    return {
        "cond": cond,
        "term": term,
        "total_count": data.get("totalCount", len(studies)),
        "fetched": len(studies),
        "status_counts": dict(sorted(status_counts.items())),
        "study_types": dict(sorted(study_types.items())),
        "phase3_interventional_in_page": phase3_interventional,
        "studies_with_posted_results_in_page": posted_results,
    }


def _or_top_vs_bottom_tertile(exposures: list[float], events: list[int]) -> float:
    s_exp = sorted(exposures)
    lo_cut = s_exp[len(s_exp) // 3]
    hi_cut = s_exp[(2 * len(s_exp)) // 3]
    hi_ev = sum(1 for x, y in zip(exposures, events) if x >= hi_cut and y == 1)
    hi_no = sum(1 for x, y in zip(exposures, events) if x >= hi_cut and y == 0)
    lo_ev = sum(1 for x, y in zip(exposures, events) if x <= lo_cut and y == 1)
    lo_no = sum(1 for x, y in zip(exposures, events) if x <= lo_cut and y == 0)
    return round((hi_ev * lo_no) / max(1, hi_no * lo_ev), 3)


def deterministic_diet_attenuation_check() -> dict:
    """Show how FFQ noise & H. pylori-/cardia pooling attenuate a true dietary risk.

    Simulates N=2400 adults (seed=20518):
      - True 24h urinary sodium Z-score X ~ N(0, 1).
      - In H. pylori+ non-cardia gastric cancer (~55% of cohort), high sodium
        strongly increases risk (logit = -2.4 + 0.80*X).
      - In H. pylori- / cardia gastric cancer (~45% of cohort), sodium has zero
        effect (logit = -2.8).
      - Self-reported FFQ adds measurement error sigma_ffq = 1.15.
      - Result: Stratified 24h-urine OR in H. pylori+ non-cardia is strong (>3.5),
        whereas pooled unstratified FFQ OR shrinks toward null!
    """
    rng = random.Random(20518)
    n = 2400
    hp_pos_urine, hp_pos_ca = [], []
    pooled_ffq, pooled_ca = [], []

    for _ in range(n):
        x_urine = rng.gauss(0.0, 1.0)
        x_ffq = x_urine + rng.gauss(0.0, 1.15)
        is_hp_noncardia = rng.random() < 0.55
        logit = (-2.4 + 0.80 * x_urine) if is_hp_noncardia else -2.8
        ca = 1 if rng.random() < (1.0 / (1.0 + math.exp(-logit))) else 0
        pooled_ffq.append(x_ffq)
        pooled_ca.append(ca)
        if is_hp_noncardia:
            hp_pos_urine.append(x_urine)
            hp_pos_ca.append(ca)

    return {
        "seed": 20518,
        "cohort_size": n,
        "hp_noncardia_24h_urine_sodium_tertile_or": _or_top_vs_bottom_tertile(hp_pos_urine, hp_pos_ca),
        "pooled_unstratified_ffq_tertile_or": _or_top_vs_bottom_tertile(pooled_ffq, pooled_ca),
    }


def main() -> int:
    report = {
        "problem_id": "HLTH-20518",
        "audit_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "python_version": sys.version.split()[0],
        "provenance": audit_provenance(),
        "clinicaltrials_gastric_diet_all": query_gastric_trials(
            'diet OR nutrition OR sodium OR salt OR "nitrate" OR "vitamin C"'
        ),
        "clinicaltrials_gastric_hpylori_diet": query_gastric_trials(
            '("Helicobacter pylori" OR "H. pylori") AND (diet OR salt OR sodium OR "nitrate" OR "nitrite" OR "nitrosamine")'
        ),
        "loophole_simulation": deterministic_diet_attenuation_check(),
    }
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
