#!/usr/bin/env python3
"""
Reproducible zero-dependency Python 3.12 live API baseline audit for HLTH-20004:
"Skin cancer in solid organ transplant recipients: still an open problem"

Queries:
1. Crossref REST API: verifies the source review (Frontiers in Medicine 2023,
   doi:10.3389/fmed.2023.1189680), Euvrard et al. NEJM 2012 (sirolimus secondary
   cSCC chemoprevention in kidney transplant recipients), and Migden et al. NEJM 2018
   (cemiplimab PD-1 blockade in advanced cSCC, which excluded SOTRs).
2. ClinicalTrials.gov REST API v2: quantifies the severe clinical-trial exclusion
   gap for solid organ transplant recipients (SOTRs) across cutaneous SCC trials,
   PD-1/PD-L1 checkpoint-inhibitor trials, and mTOR/chemoprevention trials.
3. Open Targets Platform GraphQL API v4: dynamically resolves cutaneous squamous cell
   carcinoma disease ontology and queries top associated genetic targets.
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


def query_opentargets_cscc() -> dict[str, Any]:
    search_gql = """
    query ($q: String!) {
      search(queryString: $q, entityNames: ["disease"], page: {index: 0, size: 1}) {
        hits { id name }
      }
    }
    """
    sres = fetch_json(
        "https://api.platform.opentargets.org/api/v4/graphql",
        payload={"query": search_gql, "variables": {"q": "cutaneous squamous cell carcinoma"}},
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
        "HLTH_20004_Source_Review": query_crossref("10.3389/fmed.2023.1189680"),
        "Euvrard_2012_NEJM_Sirolimus_SOTR": query_crossref("10.1056/NEJMoa1204166"),
        "Migden_2018_NEJM_Cemiplimab_cSCC": query_crossref("10.1056/NEJMoa1805131"),
    }

    cscc_all = ctgov_count(
        {
            "query.cond": "cutaneous squamous cell carcinoma OR non-melanoma skin cancer",
            "filter.advanced": "AREA[StudyType]INTERVENTIONAL",
        }
    )
    cscc_sotr = ctgov_count(
        {
            "query.cond": "skin cancer OR cutaneous squamous cell carcinoma",
            "query.term": "solid organ transplant OR kidney transplant OR transplant recipient",
            "filter.advanced": "AREA[StudyType]INTERVENTIONAL",
        }
    )
    cscc_ici_all = ctgov_count(
        {
            "query.cond": "cutaneous squamous cell carcinoma",
            "query.intr": "cemiplimab OR pembrolizumab OR nivolumab",
            "filter.advanced": "AREA[StudyType]INTERVENTIONAL",
        }
    )
    cscc_ici_sotr = ctgov_count(
        {
            "query.cond": "cutaneous squamous cell carcinoma",
            "query.intr": "cemiplimab OR pembrolizumab OR nivolumab",
            "query.term": "solid organ transplant OR kidney transplant",
            "filter.advanced": "AREA[StudyType]INTERVENTIONAL",
        }
    )
    sotr_chemoprev = ctgov_count(
        {
            "query.cond": "skin cancer OR squamous cell carcinoma",
            "query.intr": "sirolimus OR everolimus OR nicotinamide OR acitretin",
            "query.term": "transplant",
            "filter.advanced": "AREA[StudyType]INTERVENTIONAL",
        }
    )

    ot = query_opentargets_cscc()

    results = {
        "problem_id": "HLTH-20004",
        "audit_utc_timestamp": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "summary": {
            "source_is_narrative_review_without_benchmark": True,
            "ctgov_interventional_cscc_nmsc_all": cscc_all,
            "ctgov_interventional_skin_cancer_sotr": cscc_sotr,
            "ctgov_interventional_cscc_pd1_all": cscc_ici_all,
            "ctgov_interventional_cscc_pd1_sotr": cscc_ici_sotr,
            "sotr_share_of_cscc_pd1_trials_pct": round(100.0 * cscc_ici_sotr / cscc_ici_all, 1) if cscc_ici_all else 0.0,
            "ctgov_sotr_chemoprevention_or_mtor_trials": sotr_chemoprev,
            "opentargets_cscc_efo_id": ot["efo_id"],
            "opentargets_cscc_associated_targets": ot["associated_target_count"],
        },
        "crossref_literature_baseline": crossref,
        "clinicaltrials_v2_sotr_gap": {
            "interventional_cscc_nmsc_all": cscc_all,
            "interventional_skin_cancer_sotr": cscc_sotr,
            "interventional_cscc_pd1_all": cscc_ici_all,
            "interventional_cscc_pd1_sotr": cscc_ici_sotr,
            "sotr_chemoprevention_or_mtor_trials": sotr_chemoprev,
        },
        "opentargets_v4_cscc_profile": ot,
    }

    out_path = os.path.join(
        os.path.dirname(os.path.abspath(__file__)),
        "jakeybakeypants-baseline-audit-hlth20004-results.json",
    )
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(results, f, indent=2)
        f.write("\n")

    print(json.dumps(results["summary"], indent=2))
    print(f"Wrote live audit results to {out_path}")


if __name__ == "__main__":
    main()
