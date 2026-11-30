#!/usr/bin/env python3
"""Reproducible spec audit script for HLTH-20515 (Python 3.12 stdlib only).

Audits:
1. Primary paper provenance & review status via Crossref and OpenAlex APIs
   (doi:10.1016/j.esmoop.2024.102989).
2. ClinicalTrials.gov v2 REST API audit of breast cancer trials mentioning
   HER2-low / HER2-ultralow (phases, statuses, posted results, and
   ultralow/IHC-0 inclusion).
3. Ensembl GRCh38 + GTEx Portal v2 (gtex_v8) + Open Targets v4 GraphQL audit
   for ERBB2 (HER2) across Breast_Mammary_Tissue, Lung (ILD toxicity),
   Heart_Left_Ventricle, and Whole_Blood.
4. Deterministic IHC 0-vs-1+ assay noise & primary-vs-metastatic discordance
   loophole check (pure Python 3.12 stdlib).
"""
from __future__ import annotations

import datetime
import json
import random
import sys
import urllib.parse
import urllib.request
from collections import Counter

DOI = "10.1016/j.esmoop.2024.102989"
HEADERS = {"User-Agent": "unsolved-science-audit/1.0 (HLTH-20515)"}


def fetch_json(url: str, post_body: dict | None = None) -> dict:
    headers = dict(HEADERS)
    data = None
    if post_body is not None:
        headers["Content-Type"] = "application/json"
        data = json.dumps(post_body).encode("utf-8")
    req = urllib.request.Request(url, data=data, headers=headers)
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


def audit_clinical_trials() -> dict:
    cond = "breast cancer"
    term = '"HER2-low" OR "HER2 low" OR "HER2-ultralow"'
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
    phase_counts: Counter[str] = Counter()
    posted_results = 0
    mentions_ultralow_or_ihc0 = 0
    for s in studies:
        ps = s.get("protocolSection", {})
        status = ps.get("statusModule", {}).get("overallStatus", "UNKNOWN")
        phases = ps.get("designModule", {}).get("phases") or ["NONE"]
        text_blob = (
            (ps.get("identificationModule", {}).get("briefTitle") or "")
            + " "
            + (ps.get("descriptionModule", {}).get("briefSummary") or "")
        ).lower()
        status_counts[status] += 1
        phase_counts["+".join(phases)] += 1
        if s.get("hasResults"):
            posted_results += 1
        if "ultralow" in text_blob or "ihc 0" in text_blob or "her2-0" in text_blob:
            mentions_ultralow_or_ihc0 += 1
    return {
        "cond": cond,
        "term": term,
        "total_count": data.get("totalCount", len(studies)),
        "fetched": len(studies),
        "status_counts": dict(sorted(status_counts.items())),
        "phase_counts": dict(sorted(phase_counts.items())),
        "mentions_ultralow_or_ihc0_in_page": mentions_ultralow_or_ihc0,
        "studies_with_posted_results_in_page": posted_results,
    }


def audit_erbb2() -> dict:
    ens = fetch_json("https://rest.ensembl.org/lookup/symbol/homo_sapiens/ERBB2?content-type=application/json")
    eid = ens["id"]
    ginfo = fetch_json("https://gtexportal.org/api/v2/reference/gene?geneId=ERBB2")
    gencode_id = ginfo["data"][0]["gencodeId"]
    gtex = fetch_json(
        f"https://gtexportal.org/api/v2/expression/medianGeneExpression?gencodeId={urllib.parse.quote(gencode_id)}&datasetId=gtex_v8"
    )
    tissues = {row["tissueSiteDetailId"]: round(float(row["median"]), 3) for row in gtex.get("data", [])}
    ot_query = """
    query($ensemblId: String!) {
      target(ensemblId: $ensemblId) {
        id
        associatedDiseases(page: {index: 0, size: 10}) {
          rows { disease { id name } score }
        }
      }
    }
    """
    ot = fetch_json("https://api.platform.opentargets.org/api/v4/graphql", {"query": ot_query, "variables": {"ensemblId": eid}})
    rows = ((ot.get("data") or {}).get("target") or {}).get("associatedDiseases", {}).get("rows", [])
    bc = [
        {"disease_id": r["disease"]["id"], "disease_name": r["disease"]["name"], "score": round(float(r["score"]), 4)}
        for r in rows
        if "breast" in r["disease"]["name"].lower()
    ]
    return {
        "symbol": "ERBB2",
        "ensembl_id": eid,
        "gencode_id": gencode_id,
        "gtex_v8_tpm": {
            "Breast_Mammary_Tissue": tissues.get("Breast_Mammary_Tissue", 0.0),
            "Lung": tissues.get("Lung", 0.0),
            "Heart_Left_Ventricle": tissues.get("Heart_Left_Ventricle", 0.0),
            "Whole_Blood": tissues.get("Whole_Blood", 0.0),
        },
        "opentargets_breast_matches": bc[:3],
    }


def deterministic_ihc_boundary_check() -> dict:
    """Quantify IHC 0-vs-1+ boundary discordance & single-biopsy misclassification.

    Simulates N=600 metastatic HER2-non-amplified breast cancers with continuous
    true log-membrane HER2 expression x ~ N(0.3, 0.75) where quantitative
    responder threshold is x >= 0.0 (encompassing true HER2-low + ultralow):
      - Single archival IHC call adds inter-observer + antibody-clone + primary-
        to-metastatic temporal variance (sigma = 0.55) against binary cutoff 0.0.
      - Computes discordance, false exclusion as IHC 0, and false inclusion.
    """
    rng = random.Random(20515)
    n = 600
    true_pos = 0
    true_neg = 0
    false_ihc0_exclusions = 0
    false_ihc1_inclusions = 0
    discordant = 0

    for _ in range(n):
        true_her2 = rng.gauss(0.25, 0.75)
        archival_ihc_score = true_her2 + rng.gauss(0.0, 0.55)
        is_true_targetable = true_her2 >= 0.0
        called_her2_low = archival_ihc_score >= 0.0
        if is_true_targetable:
            true_pos += 1
            if not called_her2_low:
                false_ihc0_exclusions += 1
                discordant += 1
        else:
            true_neg += 1
            if called_her2_low:
                false_ihc1_inclusions += 1
                discordant += 1

    return {
        "seed": 20515,
        "cohort_size": n,
        "overall_ihc0_vs_low_discordance_rate": round(discordant / n, 4),
        "false_ihc0_exclusion_rate_among_targetable": round(false_ihc0_exclusions / true_pos, 4),
        "false_ihc1_inclusion_rate_among_true_zero": round(false_ihc1_inclusions / true_neg, 4),
    }


def main() -> int:
    report = {
        "problem_id": "HLTH-20515",
        "audit_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "python_version": sys.version.split()[0],
        "provenance": audit_provenance(),
        "clinicaltrials_her2_low": audit_clinical_trials(),
        "erbb2_genomics": audit_erbb2(),
        "loophole_simulation": deterministic_ihc_boundary_check(),
    }
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
