#!/usr/bin/env python3
"""
Zero-dependency Python 3.12 live API baseline audit for HLTH-20011:
"Face transplantation surgical options and open problems in cadaveric models:
A review article"
(Microsurgery, 2013; DOI: 10.1002/micr.22083)

Queries live public APIs:
  1. Crossref REST API: verifies the primary 2013 Microsurgery cadaveric surgical
     review and landmark long-term face-transplant outcomes literature
     (Lantieri et al., Lancet 2016).
  2. ClinicalTrials.gov v2 REST API: audits all registered face transplantation /
     facial vascularized composite allotransplantation (VCA) clinical trials,
     extracting exact study types, allocation (randomized vs. single-arm/NA),
     enrollment distributions, and primary outcome mentions of chronic rejection,
     Banff biopsy grading, or >=5-year functional reinnervation.

Produces: jakeybakeypants-baseline-results-hlth20011.json
"""

from __future__ import annotations

import json
import statistics
import sys
import time
import urllib.parse
import urllib.request
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

USER_AGENT = "unsolved-science-spec-audit/1.0 (HLTH-20011; mailto:audit@unsolved-science.org)"
TIMEOUT_SEC = 25


def http_json(url: str) -> dict[str, Any]:
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT, "Accept": "application/json"})
    with urllib.request.urlopen(req, timeout=TIMEOUT_SEC) as resp:
        raw = resp.read().decode("utf-8").strip()
        return json.loads(raw) if raw else {}


def query_crossref(doi: str) -> dict[str, Any]:
    url = f"https://api.crossref.org/works/{urllib.parse.quote(doi, safe='')}"
    payload = http_json(url)
    msg = payload["message"]
    title = (msg.get("title") or [""])[0]
    journal = (msg.get("container-title") or [""])[0]
    authors = [
        f"{a.get('given', '')} {a.get('family', '')}".strip()
        for a in (msg.get("author") or [])[:5]
    ]
    year = None
    for key in ("published-print", "published-online", "issued", "created"):
        parts = (msg.get(key) or {}).get("date-parts")
        if parts and parts[0]:
            year = parts[0][0]
            break
    return {
        "doi": doi,
        "title": title,
        "journal": journal,
        "year": year,
        "authors_first5": authors,
        "is_referenced_by_count": msg.get("is-referenced-by-count"),
        "type": msg.get("type"),
    }


def audit_face_transplant_trials() -> dict[str, Any]:
    params = {
        "query.term": '"face transplantation" OR "facial transplantation" OR "facial vascularized composite"',
        "countTotal": "true",
        "pageSize": 100,
    }
    url = "https://clinicaltrials.gov/api/v2/studies?" + urllib.parse.urlencode(params)
    resp = http_json(url)
    studies = resp.get("studies", [])
    total = int(resp.get("totalCount", len(studies)))

    enrollments: list[int] = []
    study_types: dict[str, int] = {}
    allocations: dict[str, int] = {}
    statuses: dict[str, int] = {}
    mentions_rejection = 0
    mentions_reinnervation_or_nerve = 0
    mentions_5yr_or_longterm = 0
    records = []

    for st in studies:
        proto = st.get("protocolSection", {})
        ident = proto.get("identificationModule", {})
        design = proto.get("designModule", {})
        status = proto.get("statusModule", {}).get("overallStatus", "UNKNOWN")
        stype = design.get("studyType", "UNKNOWN")
        alloc = (design.get("designInfo") or {}).get("allocation", "NA")
        enr = (design.get("enrollmentInfo") or {}).get("count")

        study_types[stype] = study_types.get(stype, 0) + 1
        allocations[alloc] = allocations.get(alloc, 0) + 1
        statuses[status] = statuses.get(status, 0) + 1
        if isinstance(enr, int):
            enrollments.append(enr)

        outcomes_mod = proto.get("outcomesModule", {})
        primary_outcomes = outcomes_mod.get("primaryOutcomes") or []
        secondary_outcomes = outcomes_mod.get("secondaryOutcomes") or []
        all_outcome_text = " ".join(
            f"{o.get('measure', '')} {o.get('timeFrame', '')} {o.get('description', '')}"
            for o in (primary_outcomes + secondary_outcomes)
        ).lower()

        has_rej = any(k in all_outcome_text for k in ("rejection", "banff", "immunosuppress", "graft survival"))
        has_nerve = any(k in all_outcome_text for k in ("nerve", "reinnervation", "sensory", "motor", "speech", "facial function"))
        has_5yr = any(k in all_outcome_text for k in ("5 year", "5-year", "five year", "60 month", "10 year", "10-year"))
        if has_rej:
            mentions_rejection += 1
        if has_nerve:
            mentions_reinnervation_or_nerve += 1
        if has_5yr:
            mentions_5yr_or_longterm += 1

        if len(records) < 10:
            records.append({
                "nct_id": ident.get("nctId"),
                "title": ident.get("briefTitle"),
                "study_type": stype,
                "allocation": alloc,
                "enrollment": enr,
                "status": status,
            })

    n = len(studies)
    return {
        "total_matching_trials": total,
        "audited_trials": n,
        "study_type_counts": study_types,
        "allocation_counts": allocations,
        "status_counts": statuses,
        "median_enrollment": int(statistics.median(enrollments)) if enrollments else None,
        "max_enrollment": max(enrollments) if enrollments else None,
        "trials_le_15_patients": sum(1 for e in enrollments if e <= 15),
        "trials_le_15_patients_pct": round(100.0 * sum(1 for e in enrollments if e <= 15) / len(enrollments), 2) if enrollments else 0.0,
        "outcomes_mentioning_rejection_or_graft_survival": mentions_rejection,
        "outcomes_mentioning_nerve_or_functional_recovery": mentions_reinnervation_or_nerve,
        "outcomes_mentioning_ge_5yr_followup": mentions_5yr_or_longterm,
        "sample_trials": records,
    }


def main() -> int:
    out_path = Path(__file__).resolve().parent / "jakeybakeypants-baseline-results-hlth20011.json"

    crossref_dois = [
        ("primary_review_2013", "10.1002/micr.22083"),
        ("lantieri_2016_lancet_10yr", "10.1016/S0140-6736(16)31138-2"),
    ]
    literature: dict[str, Any] = {}
    for label, doi in crossref_dois:
        literature[label] = query_crossref(doi)
        time.sleep(0.2)

    ctgov = audit_face_transplant_trials()
    rand_n = ctgov["allocation_counts"].get("RANDOMIZED", 0)

    result = {
        "problem_id": "HLTH-20011",
        "audit_timestamp_utc": datetime.now(timezone.utc).isoformat(),
        "python_version": sys.version.split()[0],
        "literature_crossref": literature,
        "clinicaltrials_v2_face_transplant_audit": ctgov,
        "key_loophole_findings": {
            "docker_benchmark_tier_mismatch": (
                f"HLTH-20011 cites a 2013 Microsurgery cadaveric surgical review "
                f"({literature['primary_review_2013']['is_referenced_by_count']} Crossref citations) on face "
                "transplantation, yet the problem card assigns 'tier2_simulation / docker_benchmark' "
                "('beating the public baseline') with placeholder verifier 'verifiers/pending/hlth-20011'. "
                "Microvascular anastomosis, ischemia-reperfusion, facial nerve reinnervation, and chronic "
                "allograft rejection cannot be validated in a fixed-seed Docker container."
            ),
            "cadaveric_anatomy_vs_invivo_immunology_and_function_gap": (
                "Cadaveric dissection models only test static osteomyocutaneous geometry and dye/CT angiosome "
                "perfusion—they completely omit acute/chronic T-cell and antibody-mediated rejection (AMR), "
                "lifelong triple-immunosuppression toxicity, and dynamic sensorimotor reinnervation."
            ),
            "tiny_uncontrolled_trial_evidence_base": (
                f"ClinicalTrials.gov v2 lists {ctgov['total_matching_trials']} face-transplantation trials "
                f"(audited {ctgov['audited_trials']}), with only {rand_n} randomized, median enrollment "
                f"N={ctgov['median_enrollment']} ({ctgov['trials_le_15_patients']}/{ctgov['audited_trials']} "
                f"[{ctgov['trials_le_15_patients_pct']}%] enrolling <=15 patients), and only "
                f"{ctgov['outcomes_mentioning_ge_5yr_followup']} specifying >=5-year longitudinal outcomes."
            ),
        },
    }

    out_path.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({
        "crossref_primary_cites": literature["primary_review_2013"]["is_referenced_by_count"],
        "crossref_lantieri_2016_cites": literature["lantieri_2016_lancet_10yr"]["is_referenced_by_count"],
        "ctgov_total": ctgov["total_matching_trials"],
        "ctgov_randomized": rand_n,
        "ctgov_median_enrollment": ctgov["median_enrollment"],
        "ctgov_le_15_pct": ctgov["trials_le_15_patients_pct"],
        "ctgov_ge_5yr_outcomes": ctgov["outcomes_mentioning_ge_5yr_followup"],
    }, indent=2))
    print(f"Wrote {out_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
