#!/usr/bin/env python3
"""Reproducible spec audit script for HLTH-20506 (Python 3.12 stdlib only).

Audits:
1. Primary paper provenance & review status via Crossref and OpenAlex APIs
   (doi:10.1016/j.jprot.2011.05.031).
2. ClinicalTrials.gov v2 REST API audit of studies combining renal/kidney fibrosis
   (or CKD) with proteomics / CKD273 biomarkers.
3. Ensembl GRCh38, GTEx Portal v2 (gtex_v8), and Open Targets v4 GraphQL audit
   across 5 canonical renal-fibrosis / kidney-injury proteome targets (COL1A1,
   COL3A1, FN1, TGFB1, HAVCR1), quantifying non-renal ECM expression spillover
   vs kidney-specific parenchymal signals.
4. Deterministic eGFR/proteinuria confounding check showing how urinary proteomic
   classifiers achieve high apparent AUROC on unadjusted case-control cohorts
   purely by proxying glomerular proteinuria/baseline eGFR rather than biopsy IFTA.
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

DOI = "10.1016/j.jprot.2011.05.031"
HEADERS = {"User-Agent": "unsolved-science-spec-audit/1.0 (HLTH-20506)"}
GENES = ["COL1A1", "COL3A1", "FN1", "TGFB1", "HAVCR1"]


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


def audit_gtex_and_opentargets() -> list[dict]:
    ot_query = """
    query($ensemblId: String!) {
      target(ensemblId: $ensemblId) {
        id
        associatedDiseases(page: {index: 0, size: 25}) {
          rows {
            disease { id name }
            score
          }
        }
      }
    }
    """
    records = []
    for sym in GENES:
        ens = fetch_json(f"https://rest.ensembl.org/lookup/symbol/homo_sapiens/{sym}?content-type=application/json")
        eid = ens["id"]
        ginfo = fetch_json(f"https://gtexportal.org/api/v2/reference/gene?geneId={sym}")
        gencode_id = ginfo["data"][0]["gencodeId"]
        gtex = fetch_json(
            f"https://gtexportal.org/api/v2/expression/medianGeneExpression?gencodeId={urllib.parse.quote(gencode_id)}&datasetId=gtex_v8"
        )
        tissues = {row["tissueSiteDetailId"]: round(float(row["median"]), 3) for row in gtex.get("data", [])}
        max_tissue = max(tissues.items(), key=lambda kv: kv[1]) if tissues else ("NA", 0.0)

        ot = fetch_json("https://api.platform.opentargets.org/api/v4/graphql", {"query": ot_query, "variables": {"ensemblId": eid}})
        rows = ((ot.get("data") or {}).get("target") or {}).get("associatedDiseases", {}).get("rows", [])
        ckd_match = next((r for r in rows if r["disease"]["id"] == "EFO_0003884"), None)

        records.append({
            "symbol": sym,
            "ensembl_id": eid,
            "gencode_id": gencode_id,
            "kidney_cortex_tpm": tissues.get("Kidney_Cortex", 0.0),
            "whole_blood_tpm": tissues.get("Whole_Blood", 0.0),
            "artery_aorta_tpm": tissues.get("Artery_Aorta", 0.0),
            "max_tissue": max_tissue[0],
            "max_tissue_tpm": max_tissue[1],
            "opentargets_ckd_efo_0003884_score": round(float(ckd_match["score"]), 4) if ckd_match else 0.0,
        })
    return records


def _auroc(scores: list[float], labels: list[int]) -> float:
    pos = [s for s, y in zip(scores, labels) if y == 1]
    neg = [s for s, y in zip(scores, labels) if y == 0]
    wins = sum(1.0 if p > n else (0.5 if p == n else 0.0) for p in pos for n in neg)
    return round(wins / (len(pos) * len(neg)), 4)


def deterministic_proteinuria_confounding_check() -> dict:
    """Show how unadjusted urinary proteomics proxies baseline proteinuria/eGFR.

    Simulates N=400 biopsy-proven CKD patients where urinary peptide score is driven
    by glomerular proteinuria leakage (r~0.85) with ZERO incremental causal signal
    for histological interstitial fibrosis / tubular atrophy (IFTA >= 25%) within
    matched proteinuria/eGFR strata:
      - Unstratified case-control AUROC looks high because severe IFTA has lower eGFR.
      - Within eGFR/UACR-matched strata (or incremental AUROC over eGFR+UACR),
        a proteinuria-proxy score collapses to chance (~0.50).
    """
    rng = random.Random(20506)
    n = 400
    all_scores, all_ifta = [], []
    matched_scores, matched_ifta = [], []

    for _ in range(n):
        ifta = 1 if rng.random() < 0.45 else 0
        # Fibrosis correlates with lower eGFR / higher proteinuria
        proteinuria = (1.4 if ifta else 0.0) + rng.gauss(0.0, 1.0)
        # Peptide score ONLY reads proteinuria + noise (zero direct IFTA signal)
        peptide_score = 0.85 * proteinuria + rng.gauss(0.0, 0.45)
        all_scores.append(peptide_score)
        all_ifta.append(ifta)
        if -0.4 <= proteinuria <= 1.0:
            matched_scores.append(peptide_score)
            matched_ifta.append(ifta)

    return {
        "seed": 20506,
        "cohort_size": n,
        "unadjusted_auroc_ifta": _auroc(all_scores, all_ifta),
        "proteinuria_matched_stratum_n": len(matched_ifta),
        "proteinuria_matched_auroc_ifta": _auroc(matched_scores, matched_ifta),
    }


def main() -> int:
    report = {
        "problem_id": "HLTH-20506",
        "audit_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "python_version": sys.version.split()[0],
        "provenance": audit_provenance(),
        "clinicaltrials_renal_fibrosis_proteomics": query_clinical_trials(
            '("renal fibrosis" OR "kidney fibrosis") AND ("proteomics" OR "proteomic" OR "CKD273")'
        ),
        "clinicaltrials_ckd_proteomics": query_clinical_trials(
            '"chronic kidney disease" AND ("proteomics" OR "proteomic" OR "CKD273")'
        ),
        "gtex_v8_and_opentargets": audit_gtex_and_opentargets(),
        "loophole_simulation": deterministic_proteinuria_confounding_check(),
    }
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
