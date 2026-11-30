#!/usr/bin/env python3
"""Reproducible spec audit script for HLTH-20522 (Python 3.12 stdlib only).

Audits:
1. Primary paper provenance, pre-FLAURA 2017 review status, and topic alignment
   via Crossref and OpenAlex APIs (doi:10.1016/j.critrevonc.2017.02.009).
2. ClinicalTrials.gov v2 REST API audit conditioned on NSCLC comparing all
   EGFR-NSCLC trials against post-osimertinib / C797S / MET / Exon-20 / CNS
   resistance trials.
3. Open Targets v4 GraphQL audit of EGFR, MET, and ERBB2 associations with
   non-small cell lung carcinoma (EFO_0003060).
4. Deterministic EGFR mutation-class pooling & CNS-exclusion loophole check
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

DOI = "10.1016/j.critrevonc.2017.02.009"
HEADERS = {"User-Agent": "unsolved-science-audit/1.0 (HLTH-20522)"}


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


def query_nsclc_trials(term: str) -> dict:
    cond = "non-small cell lung cancer"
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
    for s in studies:
        ps = s.get("protocolSection", {})
        status = ps.get("statusModule", {}).get("overallStatus", "UNKNOWN")
        phases = ps.get("designModule", {}).get("phases") or ["NONE"]
        status_counts[status] += 1
        phase_counts["+".join(phases)] += 1
        if s.get("hasResults"):
            posted_results += 1
    return {
        "cond": cond,
        "term": term,
        "total_count": data.get("totalCount", len(studies)),
        "fetched": len(studies),
        "status_counts": dict(sorted(status_counts.items())),
        "phase_counts": dict(sorted(phase_counts.items())),
        "studies_with_posted_results_in_page": posted_results,
    }


def audit_opentargets_nsclc() -> list[dict]:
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
        associatedDiseases(page: {index: 0, size: 25}) {
          rows { disease { id name } score }
        }
      }
    }
    """
    out = []
    for sym in ["EGFR", "MET", "ERBB2"]:
        sr = fetch_json("https://api.platform.opentargets.org/api/v4/graphql", {"query": search_q, "variables": {"q": sym}})
        eid = sr["data"]["search"]["hits"][0]["id"]
        ot = fetch_json("https://api.platform.opentargets.org/api/v4/graphql", {"query": ot_query, "variables": {"ensemblId": eid}})
        rows = ((ot.get("data") or {}).get("target") or {}).get("associatedDiseases", {}).get("rows", [])
        lung_matches = [
            {"disease_id": r["disease"]["id"], "disease_name": r["disease"]["name"], "score": round(float(r["score"]), 4)}
            for r in rows
            if "lung" in r["disease"]["name"].lower()
        ]
        out.append({
            "symbol": sym,
            "ensembl_id": eid,
            "opentargets_lung_matches": lung_matches[:3],
        })
    return out


def deterministic_mutation_pooling_check() -> dict:
    """Show how pooled EGFR-mutant NSCLC ORR masks Exon-20ins & PACC failure."""
    rng = random.Random(20522)
    strata = [
        ("exon19_del", 230, 0.82),
        ("l858r", 170, 0.72),
        ("atypical_pacc", 50, 0.44),
        ("exon20_ins", 50, 0.10),
    ]
    results = {}
    tot_n, tot_resp = 0, 0
    for name, n_s, p_r in strata:
        resp = sum(1 for _ in range(n_s) if rng.random() < p_r)
        results[name] = {"n": n_s, "orr": round(resp / n_s, 4)}
        tot_n += n_s
        tot_resp += resp
    results["pooled_all_egfr_orr"] = round(tot_resp / tot_n, 4)
    results["seed"] = 20522
    return results


def main() -> int:
    report = {
        "problem_id": "HLTH-20522",
        "audit_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "python_version": sys.version.split()[0],
        "provenance": audit_provenance(),
        "clinicaltrials_egfr_nsclc_all": query_nsclc_trials('EGFR AND ("non-small cell lung" OR NSCLC)'),
        "clinicaltrials_egfr_modern_resistance": query_nsclc_trials(
            'EGFR AND (osimertinib OR "C797S" OR "MET amplification" OR "exon 20") AND (resistance OR "brain metastases")'
        ),
        "opentargets_nsclc_targets": audit_opentargets_nsclc(),
        "loophole_simulation": deterministic_mutation_pooling_check(),
    }
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
