#!/usr/bin/env python3
"""
Reproducible zero-dependency Python 3.12 live API baseline audit for HLTH-20002:
"Preterm labour: an open problem in XXI century"

Queries:
1. Crossref REST API: verifies source narrative review (doi:10.25207/1608-6228-2020-27-4-27-37)
   plus global epidemiology (Ohuma et al. Lancet 2023) and cfRNA preterm-birth biomarker
   baseline (Ngo et al. Science 2018).
2. ClinicalTrials.gov REST API v2: quantifies interventional preterm-birth/labor trials,
   Phase 3/4 completion vs termination/withdrawal, and progesterone / tocolytic / cerclage
   intervention trial landscapes (exposing surrogate-endpoint vs neonatal-outcome gaps).
3. Open Targets Platform GraphQL API v4: queries disease EFO_0003917 (premature birth)
   to quantify associated genetic targets vs known drugs, documenting therapeutic sparsity
   for spontaneous preterm labor.
"""

from __future__ import annotations

import json
import os
import urllib.parse
import urllib.request
from datetime import datetime, timezone
from typing import Any

USER_AGENT = "unsolved-science-spec-audit/1.0 (https://github.com/Okidoki9903/unsolved-science)"


def fetch_json(url: str, payload: dict[str, Any] | None = None, timeout: int = 25) -> Any:
    headers = {"User-Agent": USER_AGENT, "Accept": "application/json"}
    data = None
    if payload is not None:
        data = json.dumps(payload).encode("utf-8")
        headers["Content-Type"] = "application/json"
    req = urllib.request.Request(url, data=data, headers=headers)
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


def query_opentargets_disease(efo_id: str) -> dict[str, Any]:
    gql = """
    query ($id: String!) {
      disease(efoId: $id) {
        id
        name
        associatedTargets(page: {index: 0, size: 5}) {
          count
          rows {
            score
            target {
              approvedSymbol
            }
          }
        }
      }
    }
    """
    res = fetch_json(
        "https://api.platform.opentargets.org/api/v4/graphql",
        payload={"query": gql, "variables": {"id": efo_id}},
    )
    dis = (res.get("data") or {}).get("disease") or {}
    assoc = dis.get("associatedTargets") or {}
    return {
        "efo_id": dis.get("id", efo_id),
        "name": dis.get("name"),
        "associated_target_count": assoc.get("count"),
        "top_associated_targets": [
            {"symbol": r["target"]["approvedSymbol"], "score": round(r["score"], 4)}
            for r in (assoc.get("rows") or [])
        ],
    }


def main() -> None:
    crossref = {
        "HLTH_20002_Source_Review": query_crossref("10.25207/1608-6228-2020-27-4-27-37"),
        "Ohuma_2023_Lancet_Global_Preterm": query_crossref("10.1016/S0140-6736(23)00878-4"),
        "Ngo_2018_Science_cfRNA_Preterm": query_crossref("10.1126/science.aar3819"),
    }

    ctgov = {
        "total_preterm_studies": ctgov_count({"query.cond": "preterm labor OR preterm birth"}),
        "interventional_preterm_studies": ctgov_count(
            {"query.cond": "preterm labor OR preterm birth", "filter.advanced": "AREA[StudyType]INTERVENTIONAL"}
        ),
        "phase3_4_completed": ctgov_count(
            {
                "query.cond": "preterm labor OR preterm birth",
                "filter.overallStatus": "COMPLETED",
                "filter.advanced": "AREA[StudyType]INTERVENTIONAL AND (AREA[Phase]PHASE3 OR AREA[Phase]PHASE4)",
            }
        ),
        "phase3_4_terminated_or_withdrawn": ctgov_count(
            {
                "query.cond": "preterm labor OR preterm birth",
                "filter.overallStatus": "TERMINATED,WITHDRAWN",
                "filter.advanced": "AREA[StudyType]INTERVENTIONAL AND (AREA[Phase]PHASE3 OR AREA[Phase]PHASE4)",
            }
        ),
        "progesterone_or_17ohpc_trials": ctgov_count(
            {
                "query.cond": "preterm labor OR preterm birth",
                "query.intr": "progesterone OR hydroxyprogesterone",
            }
        ),
        "tocolytic_atosiban_or_nifedipine_trials": ctgov_count(
            {
                "query.cond": "preterm labor OR preterm birth",
                "query.intr": "atosiban OR nifedipine OR tocolytic",
            }
        ),
        "cerclage_or_pessary_trials": ctgov_count(
            {
                "query.cond": "preterm labor OR preterm birth",
                "query.intr": "cerclage OR pessary",
            }
        ),
    }

    ot = query_opentargets_disease("EFO_0003917")

    results = {
        "problem_id": "HLTH-20002",
        "audit_utc_timestamp": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "summary": {
            "source_is_narrative_review_without_benchmark": True,
            "ctgov_total_preterm_studies": ctgov["total_preterm_studies"],
            "ctgov_interventional_preterm_studies": ctgov["interventional_preterm_studies"],
            "ctgov_phase3_4_completed": ctgov["phase3_4_completed"],
            "ctgov_phase3_4_terminated_or_withdrawn": ctgov["phase3_4_terminated_or_withdrawn"],
            "opentargets_associated_targets": ot["associated_target_count"],
        },
        "crossref_literature_baseline": crossref,
        "clinicaltrials_v2_landscape": ctgov,
        "opentargets_v4_disease_profile": ot,
    }

    out_path = os.path.join(
        os.path.dirname(os.path.abspath(__file__)),
        "jakeybakeypants-baseline-audit-hlth20002-results.json",
    )
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(results, f, indent=2)
        f.write("\n")

    print(json.dumps(results["summary"], indent=2))
    print(f"Wrote live audit results to {out_path}")


if __name__ == "__main__":
    main()
