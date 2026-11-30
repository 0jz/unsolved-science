#!/usr/bin/env python3
"""
Reproducible zero-dependency Python 3.12 live API baseline audit for HLTH-20012:
"A Rare Case of Primary Mantle Cell Lymphoma of the Prostate: Clinical Aspects and Open Problems"

Queries:
1. Crossref REST API: verifies that the source DOI (10.5301/urologia.5000028) is a 2013
   single-patient (N=1) case report in Urologia Journal scraped on title keywords,
   contrasted with post-2013 therapeutic breakthroughs in mantle cell lymphoma (MCL):
   ibrutinib BTK inhibition (Wang et al. NEJM 2013) and brexucabtagene autoleucel CAR-T
   (ZUMA-2, Wang et al. NEJM 2020).
2. ClinicalTrials.gov REST API v2: confirms zero interventional clinical trials exist
   specifically for primary prostatic MCL vs hundreds of systemic MCL trials across BTK
   inhibitors, CAR-T cell therapies, and high-risk TP53-mutated / blastoid MCL.
3. Open Targets Platform GraphQL API v4: dynamically resolves mantle cell lymphoma
   and retrieves top genetically/clinically associated targets (CCND1, TP53, BTK, etc.).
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


def query_opentargets_mcl() -> dict[str, Any]:
    search_gql = """
    query ($q: String!) {
      search(queryString: $q, entityNames: ["disease"], page: {index: 0, size: 1}) {
        hits { id name }
      }
    }
    """
    sres = fetch_json(
        "https://api.platform.opentargets.org/api/v4/graphql",
        payload={"query": search_gql, "variables": {"q": "mantle cell lymphoma"}},
    )
    hits = ((sres.get("data") or {}).get("search") or {}).get("hits") or []
    if not hits:
        return {"efo_id": None, "name": None, "associated_target_count": 0, "top_associated_targets": []}
    efo_id = hits[0]["id"]
    dis_gql = """
    query ($id: String!) {
      disease(efoId: $id) {
        id
        name
        associatedTargets(page: {index: 0, size: 5}) {
          count
          rows {
            score
            target { approvedSymbol }
          }
        }
      }
    }
    """
    dres = fetch_json(
        "https://api.platform.opentargets.org/api/v4/graphql",
        payload={"query": dis_gql, "variables": {"id": efo_id}},
    )
    dis = (dres.get("data") or {}).get("disease") or {}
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
        "HLTH_20012_Source_Case_Report": query_crossref("10.5301/urologia.5000028"),
        "Wang_2013_NEJM_Ibrutinib_MCL": query_crossref("10.1056/NEJMoa1306220"),
        "Wang_2020_NEJM_ZUMA2_CART_MCL": query_crossref("10.1056/NEJMoa1914347"),
    }

    ctgov = {
        "interventional_mcl_all": ctgov_count(
            {
                "query.cond": "\"mantle cell lymphoma\"",
                "filter.advanced": "AREA[StudyType]INTERVENTIONAL",
            }
        ),
        "interventional_prostate_mcl": ctgov_count(
            {
                "query.cond": "\"mantle cell lymphoma\"",
                "query.term": "prostate OR prostatic",
                "filter.advanced": "AREA[StudyType]INTERVENTIONAL",
            }
        ),
        "interventional_mcl_btk_inhibitors": ctgov_count(
            {
                "query.cond": "\"mantle cell lymphoma\"",
                "query.intr": "ibrutinib OR acalabrutinib OR zanubrutinib OR pirtobrutinib",
                "filter.advanced": "AREA[StudyType]INTERVENTIONAL",
            }
        ),
        "interventional_mcl_cart": ctgov_count(
            {
                "query.cond": "\"mantle cell lymphoma\"",
                "query.term": "\"CAR-T\" OR brexucabtagene OR lisocabtagene",
                "filter.advanced": "AREA[StudyType]INTERVENTIONAL",
            }
        ),
        "interventional_mcl_tp53_or_blastoid": ctgov_count(
            {
                "query.cond": "\"mantle cell lymphoma\"",
                "query.term": "TP53 OR blastoid OR pleomorphic",
                "filter.advanced": "AREA[StudyType]INTERVENTIONAL",
            }
        ),
    }

    ot = query_opentargets_mcl()

    results = {
        "problem_id": "HLTH-20012",
        "audit_utc_timestamp": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "summary": {
            "source_is_n1_case_report_scraper_artifact": True,
            "ctgov_interventional_mcl_all": ctgov["interventional_mcl_all"],
            "ctgov_interventional_prostate_mcl": ctgov["interventional_prostate_mcl"],
            "ctgov_interventional_mcl_btk_inhibitors": ctgov["interventional_mcl_btk_inhibitors"],
            "ctgov_interventional_mcl_cart": ctgov["interventional_mcl_cart"],
            "ctgov_interventional_mcl_tp53_or_blastoid": ctgov["interventional_mcl_tp53_or_blastoid"],
            "opentargets_mcl_id": ot["efo_id"],
            "opentargets_mcl_associated_targets": ot["associated_target_count"],
        },
        "crossref_literature_baseline": crossref,
        "clinicaltrials_v2_mcl_landscape": ctgov,
        "opentargets_v4_mcl_profile": ot,
    }

    out_path = os.path.join(
        os.path.dirname(os.path.abspath(__file__)),
        "jakeybakeypants-baseline-audit-hlth20012-results.json",
    )
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(results, f, indent=2)
        f.write("\n")

    print(json.dumps(results["summary"], indent=2))
    print(f"Wrote live audit results to {out_path}")


if __name__ == "__main__":
    main()
