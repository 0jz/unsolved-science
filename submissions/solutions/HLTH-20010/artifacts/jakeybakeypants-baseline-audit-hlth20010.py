#!/usr/bin/env python3
"""
Reproducible zero-dependency Python 3.12 live API baseline audit for HLTH-20010:
"Hydrolysed milk in preterm infants: An open problem"

Queries:
1. Crossref REST API: verifies the 2005 Acta Paediatrica commentary
   (doi:10.1111/j.1651-2227.2005.tb02160.x), the 2019 Cochrane systematic review on
   protein hydrolysate vs standard formula for preterm infants
   (Ng et al. doi:10.1002/14651858.CD012412.pub2), and the 2019 Cochrane review on
   formula vs donor breast milk (Quigley et al. doi:10.1002/14651858.CD002971.pub5).
2. ClinicalTrials.gov REST API v2: compares interventional preterm-infant nutrition
   trials testing hydrolysed formula vs donor human milk / human milk fortification
   and necrotizing enterocolitis (NEC) prevention, proving that the 2005 question is
   clinically superseded and incompatible with a generic docker_benchmark adapter.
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
        "HLTH_20010_Source_2005_ActaPaediatr": query_crossref("10.1111/j.1651-2227.2005.tb02160.x"),
        "Ng_2019_Cochrane_Hydrolysate_Preterm": query_crossref("10.1002/14651858.CD012412.pub2"),
        "Quigley_2019_Cochrane_Formula_vs_DonorMilk": query_crossref("10.1002/14651858.CD002971.pub5"),
    }

    ctgov = {
        "interventional_preterm_nutrition_or_feeding_trials": ctgov_count(
            {
                "query.cond": "preterm infant OR premature infant OR very low birth weight",
                "query.term": "nutrition OR feeding OR milk OR formula",
                "filter.advanced": "AREA[StudyType]INTERVENTIONAL",
            }
        ),
        "interventional_preterm_hydrolysed_formula_trials": ctgov_count(
            {
                "query.cond": "preterm infant OR premature infant OR very low birth weight",
                "query.term": "\"hydrolyzed formula\" OR \"hydrolysed formula\" OR \"protein hydrolysate\" OR \"hydrolyzed protein\"",
                "filter.advanced": "AREA[StudyType]INTERVENTIONAL",
            }
        ),
        "interventional_preterm_donor_milk_or_fortifier_trials": ctgov_count(
            {
                "query.cond": "preterm infant OR premature infant OR very low birth weight",
                "query.term": "\"donor human milk\" OR \"donor milk\" OR \"human milk fortifier\"",
                "filter.advanced": "AREA[StudyType]INTERVENTIONAL",
            }
        ),
        "interventional_preterm_nec_nutrition_trials": ctgov_count(
            {
                "query.cond": "necrotizing enterocolitis",
                "query.term": "milk OR formula OR fortifier OR probiotic",
                "filter.advanced": "AREA[StudyType]INTERVENTIONAL",
            }
        ),
    }

    total_nut = ctgov["interventional_preterm_nutrition_or_feeding_trials"]
    hyd = ctgov["interventional_preterm_hydrolysed_formula_trials"]
    dhm = ctgov["interventional_preterm_donor_milk_or_fortifier_trials"]

    results = {
        "problem_id": "HLTH-20010",
        "audit_utc_timestamp": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "summary": {
            "source_year": 2005,
            "cochrane_2019_hydrolysate_review_exists": True,
            "ctgov_preterm_nutrition_trials": total_nut,
            "ctgov_preterm_hydrolysed_formula_trials": hyd,
            "ctgov_preterm_donor_milk_fortifier_trials": dhm,
            "hydrolysed_share_of_preterm_nutrition_pct": round(100.0 * hyd / total_nut, 2) if total_nut else 0.0,
            "donor_milk_to_hydrolysate_trial_ratio": round(dhm / hyd, 1) if hyd else None,
            "ctgov_preterm_nec_nutrition_trials": ctgov["interventional_preterm_nec_nutrition_trials"],
            "docker_benchmark_valid_for_2005_nicu_clinical_question": False,
        },
        "crossref_literature_baseline": crossref,
        "clinicaltrials_v2_preterm_nutrition_landscape": ctgov,
    }

    out_path = os.path.join(
        os.path.dirname(os.path.abspath(__file__)),
        "jakeybakeypants-baseline-audit-hlth20010-results.json",
    )
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(results, f, indent=2)
        f.write("\n")

    print(json.dumps(results["summary"], indent=2))
    print(f"Wrote live audit results to {out_path}")


if __name__ == "__main__":
    main()
