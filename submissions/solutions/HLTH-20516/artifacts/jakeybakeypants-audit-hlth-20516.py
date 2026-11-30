#!/usr/bin/env python3
"""Reproducible spec audit script for HLTH-20516 (Python 3.12 stdlib only).

Audits:
1. Primary paper provenance & review status via Crossref and OpenAlex APIs
   (doi:10.1093/oncolo/oyae325).
2. ClinicalTrials.gov v2 REST API audit of studies matching
   "ovarian clear cell carcinoma": separates histology-dedicated Phase 3 RCTs
   ("clear cell" in title) from pooled epithelial ovarian cancer trials and
   tracks posted results.
3. Ensembl GRCh38 + Open Targets v4 GraphQL audit contrasting OCCC drivers
   (ARID1A, PIK3CA) vs HGSC drivers (TP53, BRCA1) for clear cell vs serous
   ovarian disease ontologies.
4. Deterministic HGSC-extrapolation loophole check (pure Python 3.12 stdlib):
   demonstrates how an all-comers EOC trial (85% HGSC, 15% OCCC) passes an
   overall ORR >= 60% threshold while failing OCCC (<20% ORR).
"""
from __future__ import annotations

import datetime
import json
import random
import sys
import urllib.parse
import urllib.request
from collections import Counter

DOI = "10.1093/oncolo/oyae325"
HEADERS = {"User-Agent": "unsolved-science-audit/1.0 (HLTH-20516)"}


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
    cond = "ovarian clear cell carcinoma"
    url = (
        "https://clinicaltrials.gov/api/v2/studies?query.cond="
        + urllib.parse.quote(cond)
        + "&pageSize=100&countTotal=true"
    )
    data = fetch_json(url)
    studies = data.get("studies", [])
    status_counts: Counter[str] = Counter()
    phase_counts: Counter[str] = Counter()
    posted_results = 0
    occc_title_dedicated = 0
    occc_title_phase3 = 0
    occc_title_phase3_with_results = 0

    for s in studies:
        ps = s.get("protocolSection", {})
        title = (ps.get("identificationModule", {}).get("briefTitle") or "").lower()
        status = ps.get("statusModule", {}).get("overallStatus", "UNKNOWN")
        phases = ps.get("designModule", {}).get("phases") or ["NONE"]
        status_counts[status] += 1
        phase_counts["+".join(phases)] += 1
        if s.get("hasResults"):
            posted_results += 1
        if "clear cell" in title or "occc" in title:
            occc_title_dedicated += 1
            if "PHASE3" in phases:
                occc_title_phase3 += 1
                if s.get("hasResults"):
                    occc_title_phase3_with_results += 1

    return {
        "cond": cond,
        "total_count": data.get("totalCount", len(studies)),
        "fetched": len(studies),
        "status_counts": dict(sorted(status_counts.items())),
        "phase_counts": dict(sorted(phase_counts.items())),
        "studies_with_posted_results_in_page": posted_results,
        "occc_dedicated_title_in_page": occc_title_dedicated,
        "occc_dedicated_phase3_in_page": occc_title_phase3,
        "occc_dedicated_phase3_with_results_in_page": occc_title_phase3_with_results,
    }


def audit_driver_genes() -> list[dict]:
    search_q = """
    query($q: String!) {
      search(queryString: $q, entityNames: ["target"], page: {index: 0, size: 1}) {
        hits { id name }
      }
    }
    """
    ot_query = """
    query($ensemblId: String!) {
      target(ensemblId: $ensemblId) {
        id
        associatedDiseases(page: {index: 0, size: 30}) {
          rows { disease { id name } score }
        }
      }
    }
    """
    out = []
    for sym, role in [
        ("ARID1A", "OCCC signature loss-of-function (~50%)"),
        ("PIK3CA", "OCCC signature activating driver (~40%)"),
        ("TP53", "HGSC near-universal driver (>95%; rare in OCCC)"),
        ("BRCA1", "HGSC HRD driver (~15-20%; uncommon in OCCC)"),
    ]:
        sr = fetch_json("https://api.platform.opentargets.org/api/v4/graphql", {"query": search_q, "variables": {"q": sym}})
        eid = sr["data"]["search"]["hits"][0]["id"]
        ot = fetch_json("https://api.platform.opentargets.org/api/v4/graphql", {"query": ot_query, "variables": {"ensemblId": eid}})
        rows = ((ot.get("data") or {}).get("target") or {}).get("associatedDiseases", {}).get("rows", [])
        ov_matches = [
            {"disease_id": r["disease"]["id"], "disease_name": r["disease"]["name"], "score": round(float(r["score"]), 4)}
            for r in rows
            if "ovarian" in r["disease"]["name"].lower()
        ]
        out.append({"symbol": sym, "ensembl_id": eid, "role": role, "opentargets_ovarian_matches": ov_matches[:4]})
    return out


def deterministic_hgsc_extrapolation_check() -> dict:
    """Quantify how HGSC-dominated EOC trials mask OCCC platinum resistance."""
    rng = random.Random(20516)
    n_hgsc, p_hgsc = 425, 0.75
    n_occc, p_occc = 75, 0.18
    r_hgsc = sum(1 for _ in range(n_hgsc) if rng.random() < p_hgsc)
    r_occc = sum(1 for _ in range(n_occc) if rng.random() < p_occc)
    n_total = n_hgsc + n_occc
    return {
        "seed": 20516,
        "n_total": n_total,
        "hgsc_fraction": round(n_hgsc / n_total, 2),
        "occc_fraction": round(n_occc / n_total, 2),
        "hgsc_orr": round(r_hgsc / n_hgsc, 4),
        "occc_orr": round(r_occc / n_occc, 4),
        "pooled_eoc_orr_passes_60pct": round((r_hgsc + r_occc) / n_total, 4),
    }


def main() -> int:
    report = {
        "problem_id": "HLTH-20516",
        "audit_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "python_version": sys.version.split()[0],
        "provenance": audit_provenance(),
        "clinicaltrials_occc": audit_clinical_trials(),
        "driver_genes_opentargets": audit_driver_genes(),
        "loophole_simulation": deterministic_hgsc_extrapolation_check(),
    }
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
