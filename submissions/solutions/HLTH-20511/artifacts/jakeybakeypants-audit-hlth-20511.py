#!/usr/bin/env python3
"""Reproducible spec audit script for HLTH-20511 (Python 3.12 stdlib only).

Audits:
1. Primary paper provenance & review status via Crossref and OpenAlex APIs
   (doi:10.1002/cbin.11928).
2. ClinicalTrials.gov v2 REST API audit of registered studies evaluating
   SARS-CoV-2 multiorgan tropism / autopsy / biopsy / ACE2 evidence.
3. GTEx Portal v2 (gtex_v8) multi-organ expression audit of canonical
   SARS-CoV-2 entry factors (ACE2, TMPRSS2, CTSL, FURIN, NRP1) across Lung,
   Heart_Left_Ventricle, Kidney_Cortex, Small_Intestine_Terminal_Ileum,
   Brain_Cortex, and Whole_Blood, quantifying why receptor expression alone
   mismatches clinical organ failure.
4. Deterministic genomic-vs-subgenomic RNA & blood-carryover loophole check
   (pure Python 3.12 stdlib).
"""
from __future__ import annotations

import datetime
import json
import sys
import urllib.parse
import urllib.request
from collections import Counter

DOI = "10.1002/cbin.11928"
HEADERS = {"User-Agent": "unsolved-science-spec-audit/1.0 (HLTH-20511)"}
ENTRY_GENES = ["ACE2", "TMPRSS2", "CTSL", "FURIN", "NRP1"]
ORGANS = [
    "Lung",
    "Heart_Left_Ventricle",
    "Kidney_Cortex",
    "Small_Intestine_Terminal_Ileum",
    "Brain_Cortex",
    "Whole_Blood",
]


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


def audit_clinical_trials() -> dict:
    expr = '"SARS-CoV-2" AND ("tropism" OR "multiorgan" OR "multi-organ") AND ("autopsy" OR "biopsy" OR "ACE2")'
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


def audit_gtex_entry_factors() -> dict:
    matrix: dict[str, dict[str, float]] = {}
    for sym in ENTRY_GENES:
        ginfo = fetch_json(f"https://gtexportal.org/api/v2/reference/gene?geneId={sym}")
        gencode_id = ginfo["data"][0]["gencodeId"]
        gtex = fetch_json(
            f"https://gtexportal.org/api/v2/expression/medianGeneExpression?gencodeId={urllib.parse.quote(gencode_id)}&datasetId=gtex_v8"
        )
        by_tissue = {row["tissueSiteDetailId"]: round(float(row["median"]), 3) for row in gtex.get("data", [])}
        matrix[sym] = {org: by_tissue.get(org, 0.0) for org in ORGANS}
    return matrix


def deterministic_tropism_loophole_check(gtex_matrix: dict[str, dict[str, float]]) -> dict:
    """Contrast ACE2*TMPRSS2 co-expression ranking & bulk RT-qPCR carryover.

    1. Bulk RNA-seq receptor-coexpression proxy (min(ACE2, TMPRSS2) TPM) ranks
       Small_Intestine_Terminal_Ileum far above Lung and Heart_Left_Ventricle
       (where TMPRSS2 is near-zero), mismatching clinical organ-failure severity.
    2. Bulk tissue RT-qPCR carryover: a perfused organ containing 5% blood by
       volume from a viremic patient (10^6 genomic RNA copies/mL, 0 replicating
       sgRNA in parenchyma) yields 50,000 copies/g tissue homogenate (Ct ~ 27-29),
       falsely triggering positive tissue infection without sgRNA/ISH verification.
    """
    coexpr_min = {
        org: round(min(gtex_matrix["ACE2"][org], gtex_matrix["TMPRSS2"][org]), 3)
        for org in ORGANS
    }
    ileum_vs_lung_ratio = round(
        coexpr_min["Small_Intestine_Terminal_Ileum"] / max(0.001, coexpr_min["Lung"]), 2
    )

    blood_genomic_copies_per_ml = 1_000_000.0
    residual_blood_frac_ml_per_g = 0.05
    parenchymal_replicating_sgrna = 0.0
    carryover_copies_per_g = blood_genomic_copies_per_ml * residual_blood_frac_ml_per_g

    return {
        "gtex_v8_min_ace2_tmprss2_tpm": coexpr_min,
        "ileum_to_lung_coexpression_ratio": ileum_vs_lung_ratio,
        "heart_ace2_vs_tmprss2_tpm": {
            "ACE2": gtex_matrix["ACE2"]["Heart_Left_Ventricle"],
            "TMPRSS2": gtex_matrix["TMPRSS2"]["Heart_Left_Ventricle"],
        },
        "viremic_blood_carryover_copies_per_g": int(carryover_copies_per_g),
        "true_parenchymal_replicating_sgrna": int(parenchymal_replicating_sgrna),
    }


def main() -> int:
    gtex_matrix = audit_gtex_entry_factors()
    report = {
        "problem_id": "HLTH-20511",
        "audit_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "python_version": sys.version.split()[0],
        "provenance": audit_provenance(),
        "clinicaltrials_tropism": audit_clinical_trials(),
        "gtex_v8_entry_factors_tpm": gtex_matrix,
        "loophole_simulation": deterministic_tropism_loophole_check(gtex_matrix),
    }
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
