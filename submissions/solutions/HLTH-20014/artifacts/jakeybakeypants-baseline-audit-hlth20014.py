#!/usr/bin/env python3
"""
Reproducible zero-dependency Python 3.12 live API baseline audit for HLTH-20014:
"Immersive Virtual Learning Environments for Healthcare Education: State-of-Art and Open Problems"

Queries:
1. Crossref REST API: verifies the 2024 Cureus narrative review (doi:10.7759/cureus.68483)
   and the landmark JMIR systematic review & meta-analysis on VR in health professions
   education (Kyaw et al. JMIR 2019, doi:10.2196/12959).
2. ClinicalTrials.gov REST API v2: audits interventional VR healthcare-education trials,
   quantifying the severe gaps in posted trial results, blinded OSCE/clinical-transfer
   endpoints (Kirkpatrick Level 3-4), longitudinal retention, and cybersickness reporting.
"""

from __future__ import annotations

import json
import os
import urllib.parse
import urllib.request
from datetime import datetime, timezone
from typing import Any

USER_AGENT = "unsolved-science-spec-audit/1.0 (https://github.com/Okidoki9903/unsolved-science)"


def fetch_json(url: str, timeout: int = 25) -> Any:
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT, "Accept": "application/json"})
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        raw = resp.read().decode("utf-8")
        return json.loads(raw) if raw.strip() else {}


def query_crossref(doi: str) -> dict[str, Any]:
    msg = fetch_json(f"https://api.crossref.org/works/{urllib.parse.quote(doi)}").get("message", {})
    issued = msg.get("issued", {}).get("date-parts", [[None]])
    return {
        "doi": doi,
        "url": f"https://doi.org/{doi}",
        "title": (msg.get("title") or [""])[0],
        "container_title": (msg.get("container-title") or [""])[0],
        "year": issued[0][0] if issued and issued[0] else None,
        "citation_count_crossref": msg.get("is-referenced-by-count"),
    }


def ctgov_count(params: dict[str, str]) -> int:
    q = dict(params)
    q["countTotal"] = "true"
    q["pageSize"] = "1"
    url = "https://clinicaltrials.gov/api/v2/studies?" + urllib.parse.urlencode(q)
    res = fetch_json(url)
    return int(res.get("totalCount", 0))


def main() -> None:
    crossref = {
        "HLTH_20014_Source_2024_Cureus": query_crossref("10.7759/cureus.68483"),
        "Kyaw_2019_JMIR_VR_Health_Ed_MetaAnalysis": query_crossref("10.2196/12959"),
    }

    base_term = "\"virtual reality\" AND (\"medical education\" OR \"surgical training\" OR \"nursing education\" OR \"healthcare education\" OR \"clinical training\")"

    total_vr_ed = ctgov_count(
        {
            "query.term": base_term,
            "filter.advanced": "AREA[StudyType]INTERVENTIONAL",
        }
    )
    vr_ed_completed = ctgov_count(
        {
            "query.term": base_term,
            "filter.overallStatus": "COMPLETED",
            "filter.advanced": "AREA[StudyType]INTERVENTIONAL",
        }
    )
    vr_ed_with_results = ctgov_count(
        {
            "query.term": base_term,
            "filter.advanced": "AREA[StudyType]INTERVENTIONAL AND AREA[HasResults]true",
        }
    )
    vr_ed_osce_or_transfer = ctgov_count(
        {
            "query.term": f"({base_term}) AND (OSCE OR \"operating room\" OR \"patient outcome\" OR \"skill transfer\")",
            "filter.advanced": "AREA[StudyType]INTERVENTIONAL",
        }
    )
    vr_ed_retention = ctgov_count(
        {
            "query.term": f"({base_term}) AND (\"skill retention\" OR \"knowledge retention\" OR \"6 months\" OR \"3 months\")",
            "filter.advanced": "AREA[StudyType]INTERVENTIONAL",
        }
    )
    vr_ed_cybersickness = ctgov_count(
        {
            "query.term": f"({base_term}) AND (cybersickness OR \"motion sickness\" OR \"simulator sickness\")",
            "filter.advanced": "AREA[StudyType]INTERVENTIONAL",
        }
    )

    results = {
        "problem_id": "HLTH-20014",
        "audit_utc_timestamp": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "summary": {
            "source_is_narrative_pedagogy_review": True,
            "ctgov_interventional_vr_healthcare_ed_trials": total_vr_ed,
            "ctgov_vr_ed_completed": vr_ed_completed,
            "ctgov_vr_ed_with_posted_results": vr_ed_with_results,
            "posted_results_share_pct": round(100.0 * vr_ed_with_results / total_vr_ed, 1) if total_vr_ed else 0.0,
            "ctgov_vr_ed_osce_or_clinical_transfer": vr_ed_osce_or_transfer,
            "osce_transfer_share_pct": round(100.0 * vr_ed_osce_or_transfer / total_vr_ed, 1) if total_vr_ed else 0.0,
            "ctgov_vr_ed_longitudinal_retention": vr_ed_retention,
            "ctgov_vr_ed_cybersickness_tracked": vr_ed_cybersickness,
            "cybersickness_tracking_share_pct": round(100.0 * vr_ed_cybersickness / total_vr_ed, 1) if total_vr_ed else 0.0,
            "docker_benchmark_valid_for_human_pedagogy_transfer": False,
        },
        "crossref_literature_baseline": crossref,
        "clinicaltrials_v2_vr_education_landscape": {
            "interventional_vr_healthcare_ed_trials": total_vr_ed,
            "completed": vr_ed_completed,
            "with_posted_results": vr_ed_with_results,
            "osce_or_clinical_transfer": vr_ed_osce_or_transfer,
            "longitudinal_retention": vr_ed_retention,
            "cybersickness_tracked": vr_ed_cybersickness,
        },
    }

    out_path = os.path.join(
        os.path.dirname(os.path.abspath(__file__)),
        "jakeybakeypants-baseline-audit-hlth20014-results.json",
    )
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(results, f, indent=2)
        f.write("\n")

    print(json.dumps(results["summary"], indent=2))
    print(f"Wrote live audit results to {out_path}")


if __name__ == "__main__":
    main()
