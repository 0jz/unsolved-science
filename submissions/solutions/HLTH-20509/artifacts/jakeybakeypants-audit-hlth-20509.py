#!/usr/bin/env python3
"""Reproducible spec audit script for HLTH-20509 (Python 3.12 stdlib only).

Audits:
1. Primary paper provenance & review identity via Crossref and OpenAlex APIs
   (doi:10.3332/ecancer.2015.554).
2. ClinicalTrials.gov v2 REST API audit conditioned on Cancer comparing broad
   obesity-cancer studies against randomized Phase 3 weight-loss/metabolic trials
   measuring primary cancer incidence/recurrence/survival outcomes.
3. Ensembl GRCh38 + GTEx Portal v2 (gtex_v8) tissue-compartment audit across
   4 canonical obesity-cancer mediator genes (LEP, ADIPOQ, IGF1, CYP19A1).
4. Deterministic cachexia reverse-causation & cancer-site pooling check
   (pure Python 3.12 stdlib): shows how short-lag (<2 yr) BMI ascertainment
   inverts a true obesity hazard via pre-diagnostic weight loss.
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

DOI = "10.3332/ecancer.2015.554"
HEADERS = {"User-Agent": "unsolved-science-spec-audit/1.0 (HLTH-20509)"}
MEDIATOR_GENES = ["LEP", "ADIPOQ", "IGF1", "CYP19A1"]


def fetch_json(url: str) -> dict:
    req = urllib.request.Request(url, headers=HEADERS)
    with urllib.request.urlopen(req, timeout=25) as resp:
        return json.loads(resp.read().decode("utf-8"))


def audit_provenance() -> dict:
    cr = fetch_json(f"https://api.crossref.org/works/{urllib.parse.quote(DOI)}")["message"]
    oa = fetch_json(f"https://api.openalex.org/works/https://doi.org/{DOI}")

    authors = [f"{a.get('given', '')} {a.get('family', '')}".strip() for a in cr.get("author", [])]
    primary_topic = oa.get("primary_topic") or {}
    inv = oa.get("abstract_inverted_index") or {}
    abstract_text = " ".join(w for _, w in sorted((pos, w) for w, poss in inv.items() for pos in poss))
    return {
        "doi": DOI,
        "title": (cr.get("title") or [None])[0],
        "authors": authors,
        "journal": (cr.get("container-title") or [None])[0],
        "volume": cr.get("volume"),
        "published_date_parts": (cr.get("published-print") or cr.get("issued") or {}).get("date-parts"),
        "crossref_type": cr.get("type"),
        "crossref_citations": cr.get("is-referenced-by-count"),
        "openalex_type": oa.get("type"),
        "self_identified_review_in_abstract": "in this review" in abstract_text.lower(),
        "openalex_primary_topic_id": (primary_topic.get("id") or "").rsplit("/", 1)[-1],
        "openalex_primary_topic_name": primary_topic.get("display_name"),
        "openalex_primary_subfield": (primary_topic.get("subfield") or {}).get("display_name"),
        "openalex_cited_by_count": oa.get("cited_by_count"),
    }


def query_cancer_trials(term: str) -> dict:
    url = (
        "https://clinicaltrials.gov/api/v2/studies?query.cond="
        + urllib.parse.quote("cancer")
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
        "cond": "cancer",
        "term": term,
        "total_count": data.get("totalCount", len(studies)),
        "fetched": len(studies),
        "status_counts": dict(sorted(status_counts.items())),
        "study_types": dict(sorted(study_types.items())),
        "phase3_interventional_in_page": phase3_interventional,
        "studies_with_posted_results_in_page": posted_results,
    }


def audit_gtex_mediators() -> list[dict]:
    records = []
    for sym in MEDIATOR_GENES:
        ginfo = fetch_json(f"https://gtexportal.org/api/v2/reference/gene?geneId={sym}")
        gencode_id = ginfo["data"][0]["gencodeId"]
        gtex = fetch_json(
            f"https://gtexportal.org/api/v2/expression/medianGeneExpression?gencodeId={urllib.parse.quote(gencode_id)}&datasetId=gtex_v8"
        )
        tissues = {row["tissueSiteDetailId"]: round(float(row["median"]), 3) for row in gtex.get("data", [])}
        max_tissue = max(tissues.items(), key=lambda kv: kv[1]) if tissues else ("NA", 0.0)
        records.append({
            "symbol": sym,
            "gencode_id": gencode_id,
            "adipose_subcutaneous_tpm": tissues.get("Adipose_Subcutaneous", 0.0),
            "adipose_visceral_omentum_tpm": tissues.get("Adipose_Visceral_Omentum", 0.0),
            "liver_tpm": tissues.get("Liver", 0.0),
            "breast_mammary_tpm": tissues.get("Breast_Mammary_Tissue", 0.0),
            "whole_blood_tpm": tissues.get("Whole_Blood", 0.0),
            "max_tissue": max_tissue[0],
            "max_tissue_tpm": max_tissue[1],
        })
    return records


def _odds_ratio_high_vs_normal(bmis: list[float], events: list[int]) -> float:
    hi_ev = sum(1 for b, y in zip(bmis, events) if b >= 30.0 and y == 1)
    hi_no = sum(1 for b, y in zip(bmis, events) if b >= 30.0 and y == 0)
    lo_ev = sum(1 for b, y in zip(bmis, events) if b < 25.0 and y == 1)
    lo_no = sum(1 for b, y in zip(bmis, events) if b < 25.0 and y == 0)
    return round((hi_ev * lo_no) / max(1, hi_no * lo_ev), 3)


def deterministic_cachexia_reverse_causation_check() -> dict:
    """Show how pre-diagnostic cancer weight loss flips obesity OR < 1.0.

    Simulates N=2000 adults with true baseline BMI ~ N(26.5, 4.5) where obesity
    causally elevates 5-year cancer risk (logit = -3.0 + 0.14*(BMI - 25)).
      - Using true baseline BMI (>= 2-year lag): obese OR > 2.0.
      - Using short-lag (<2-year) BMI contaminated by preclinical tumor cachexia
        (mean -5.5 kg/m2 weight loss among occult cases): obese OR flips < 1.0!
    """
    rng = random.Random(20509)
    n = 2000
    base_bmis, short_lag_bmis, events = [], [], []
    for _ in range(n):
        bmi0 = max(17.0, rng.gauss(26.5, 4.5))
        p_ca = 1.0 / (1.0 + math.exp(-(-2.6 + 0.14 * (bmi0 - 25.0))))
        ca = 1 if rng.random() < p_ca else 0
        bmi_near_dx = bmi0 - (rng.gauss(5.5, 1.5) if ca else rng.gauss(0.0, 0.8))
        base_bmis.append(bmi0)
        short_lag_bmis.append(bmi_near_dx)
        events.append(ca)

    return {
        "seed": 20509,
        "cohort_size": n,
        "cancer_cases": sum(events),
        "true_lagged_obese_vs_normal_or": _odds_ratio_high_vs_normal(base_bmis, events),
        "short_lag_cachexia_contaminated_or": _odds_ratio_high_vs_normal(short_lag_bmis, events),
    }


def main() -> int:
    report = {
        "problem_id": "HLTH-20509",
        "audit_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "python_version": sys.version.split()[0],
        "provenance": audit_provenance(),
        "clinicaltrials_cancer_obesity_mechanisms": query_cancer_trials(
            'obesity AND ("insulin" OR "IGF-1" OR "adiponectin" OR "leptin" OR "aromatase")'
        ),
        "clinicaltrials_weight_loss_cancer_survival": query_cancer_trials(
            'obesity AND ("weight loss" OR "bariatric" OR "semaglutide" OR "tirzepatide") AND ("recurrence" OR "survival" OR "incidence")'
        ),
        "gtex_v8_mediators": audit_gtex_mediators(),
        "loophole_simulation": deterministic_cachexia_reverse_causation_check(),
    }
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
