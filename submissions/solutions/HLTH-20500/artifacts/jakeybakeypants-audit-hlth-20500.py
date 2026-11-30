#!/usr/bin/env python3
"""Reproducible spec audit script for HLTH-20500 (Python 3.12 stdlib only).

Audits:
1. Primary paper provenance & subfield alignment via Crossref and OpenAlex APIs
   (doi:10.1016/j.exphem.2023.12.001).
2. Clinical translation landscape via ClinicalTrials.gov v2 REST API for
   ex vivo HSC / umbilical cord blood expansion trials (general + named modalities:
   omidubicel/NiCord, UM171/ECT-001, StemRegenin-1/MGTA-456).
3. Deterministic lineage-dilution loophole check showing how bulk CD34+/TNC
   fold-expansion passes naive in-vitro criteria while depleting serial-transplantable
   long-term repopulating HSCs (LT-HSCs / CRUs).
"""
from __future__ import annotations

import datetime
import json
import sys
import urllib.parse
import urllib.request
from collections import Counter

DOI = "10.1016/j.exphem.2023.12.001"
HEADERS = {"User-Agent": "unsolved-science-spec-audit/1.0 (HLTH-20500)"}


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


def query_clinical_trials(expr: str) -> dict:
    url = (
        "https://clinicaltrials.gov/api/v2/studies?query.term="
        + urllib.parse.quote(expr)
        + "&pageSize=100&countTotal=true"
    )
    data = fetch_json(url)
    studies = data.get("studies", [])
    status_counts: Counter[str] = Counter()
    phase_counts: Counter[str] = Counter()
    phase3_ids: list[str] = []
    surrogate_or_feasibility_primary = 0

    for s in studies:
        ps = s.get("protocolSection", {})
        nct = ps.get("identificationModule", {}).get("nctId", "")
        status = ps.get("statusModule", {}).get("overallStatus", "UNKNOWN")
        phases = ps.get("designModule", {}).get("phases") or ["NONE"]
        status_counts[status] += 1
        phase_key = "+".join(phases)
        phase_counts[phase_key] += 1
        if "PHASE3" in phases:
            phase3_ids.append(nct)
        prim = " ".join(
            (o.get("measure") or "").lower()
            for o in ps.get("outcomesModule", {}).get("primaryOutcomes", [])
        )
        if any(tok in prim for tok in ("expansion", "feasibility", "cd34", "safety", "toxicit", "dose")):
            surrogate_or_feasibility_primary += 1

    return {
        "query": expr,
        "total_count": data.get("totalCount", len(studies)),
        "fetched": len(studies),
        "status_counts": dict(sorted(status_counts.items())),
        "phase_counts": dict(sorted(phase_counts.items())),
        "phase3_nct_ids": sorted(phase3_ids),
        "surrogate_safety_or_feasibility_primary_count": surrogate_or_feasibility_primary,
    }


def deterministic_loophole_check() -> dict:
    """Contrast progenitor-driven CD34+ expansion vs true LT-HSC CRU retention.

    Deterministic 7-division discrete cascade starting from 100 LT-HSCs (1.0x):
      - Naive differentiative protocol ('progenitor_trap'):
        Each division retains p_self = 0.45 LT-HSC self-renewal (0.90 daughters/div)
        while differentiating daughters amplify 2^1.35x per division into bulk CD34+/TNC.
      - Authentic LT-HSC expansion protocol ('true_lt_hsc'):
        Each division retains p_self = 0.72 LT-HSC self-renewal (1.44 daughters/div).
    """
    n0_lt_hsc = 100.0
    divisions = 7

    def simulate(p_self: float, prog_amp_per_div: float) -> dict:
        lt_hsc = n0_lt_hsc
        progenitors = 0.0
        for _ in range(divisions):
            self_daughters = 2.0 * p_self * lt_hsc
            diff_daughters = 2.0 * (1.0 - p_self) * lt_hsc
            progenitors = progenitors * prog_amp_per_div + diff_daughters * prog_amp_per_div
            lt_hsc = self_daughters
        total_cd34_like = lt_hsc + progenitors
        return {
            "final_lt_hsc": round(lt_hsc, 2),
            "lt_hsc_fold_change": round(lt_hsc / n0_lt_hsc, 3),
            "final_bulk_cd34_like": round(total_cd34_like, 2),
            "bulk_cd34_fold_change": round(total_cd34_like / n0_lt_hsc, 2),
            "lt_hsc_purity_fraction": round(lt_hsc / total_cd34_like, 5),
        }

    return {
        "initial_lt_hsc_count": int(n0_lt_hsc),
        "divisions": divisions,
        "progenitor_trap_protocol": simulate(p_self=0.45, prog_amp_per_div=1.65),
        "true_lt_hsc_protocol": simulate(p_self=0.72, prog_amp_per_div=1.30),
    }


def main() -> int:
    report = {
        "problem_id": "HLTH-20500",
        "audit_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "python_version": sys.version.split()[0],
        "provenance": audit_provenance(),
        "clinicaltrials_general": query_clinical_trials(
            '("hematopoietic stem" OR "cord blood") AND ("ex vivo" OR "ex-vivo") AND expansion'
        ),
        "clinicaltrials_modalities": query_clinical_trials(
            "omidubicel OR NiCord OR UM171 OR ECT-001 OR StemRegenin OR HSC835 OR MGTA-456"
        ),
        "loophole_simulation": deterministic_loophole_check(),
    }
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
