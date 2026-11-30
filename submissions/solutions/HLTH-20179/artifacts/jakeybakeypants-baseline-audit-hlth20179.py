#!/usr/bin/env python3
"""
Baseline clinical-registry & target-benchmark audit for HLTH-20179:
"Medicinal Mushrooms for Glycemic Control in Diabetes Mellitus: History,
Current Status, Future Perspectives, and Unsolved Problems (Review)"
(Int. J. Med. Mushrooms 13(5), 2011, doi:10.1615/intjmedmushr.v13.i5.10)

Queries three live public APIs using only the Python 3.12 standard library:
  1. Crossref REST API: bibliographic verification of doi:10.1615/intjmedmushr.v13.i5.10.
  2. ClinicalTrials.gov REST API v2: audits all registered medicinal-mushroom
     diabetes trials (Ganoderma, Agaricus, Grifola, Cordyceps, Hericium,
     Pleurotus, mushroom) plus beta-glucan diabetes trials for sample size,
     completion status, and HbA1c primary-endpoint coverage.
  3. Open Targets Platform v4 GraphQL API: retrieves Type 2 Diabetes Mellitus
     (MONDO_0005148) validated target benchmark and Metformin (CHEMBL1431)
     approved comparator metadata.

Run:
    python3 jakeybakeypants-baseline-audit-hlth20179.py

Writes jakeybakeypants-baseline-results-hlth20179.json next to this script.
Exits 0 only if all 3 APIs succeed and 0 completed N>=200 mushroom HbA1c RCTs
are confirmed.
"""
from __future__ import annotations

from datetime import datetime, timezone
import json
import pathlib
import urllib.parse
import urllib.request

SOURCE_DOI = "10.1615/intjmedmushr.v13.i5.10"
MUSHROOM_QUERY = (
    "https://clinicaltrials.gov/api/v2/studies?query.intr="
    + urllib.parse.quote("Ganoderma OR Agaricus OR Grifola OR Cordyceps OR Hericium OR Pleurotus OR mushroom")
    + "&query.cond=Diabetes&pageSize=50&countTotal=true"
)
BETAGLUCAN_QUERY = (
    "https://clinicaltrials.gov/api/v2/studies?query.intr=beta-glucan"
    "&query.cond=Diabetes&pageSize=20&countTotal=true"
)
OT_QUERY = """
query {
  disease(efoId: "MONDO_0005148") {
    id
    name
    associatedTargets(page: {index: 0, size: 5}) {
      count
      rows { score target { approvedSymbol } }
    }
  }
  drug(chemblId: "CHEMBL1431") {
    id
    name
    maximumClinicalStage
  }
}
"""


def fetch_json(url: str, body: dict | None = None) -> dict:
    headers = {
        "User-Agent": "unsolved-science-hlth20179-spec-audit/1.0 (mailto:audit@unsolvedscience.org)",
        "Accept": "application/json",
    }
    data = None
    if body is not None:
        headers["Content-Type"] = "application/json"
        data = json.dumps(body).encode("utf-8")
    req = urllib.request.Request(url, data=data, headers=headers)
    with urllib.request.urlopen(req, timeout=30) as resp:
        return json.loads(resp.read().decode("utf-8"))


def fetch_crossref(doi: str) -> dict:
    msg = fetch_json(f"https://api.crossref.org/works/{doi}")["message"]
    pub = (
        msg.get("published-print")
        or msg.get("published-online")
        or msg.get("issued")
        or {}
    )
    year = (pub.get("date-parts") or [[None]])[0][0]
    authors = [
        f"{a.get('given', '')} {a.get('family', '')}".strip()
        for a in (msg.get("author") or [])
    ]
    return {
        "doi": doi,
        "title": (msg.get("title") or [""])[0],
        "journal": (msg.get("container-title") or [""])[0],
        "year": year,
        "authors": authors,
        "cited_by_count": msg.get("is-referenced-by-count"),
    }


def main() -> int:
    queried_at = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    paper = fetch_crossref(SOURCE_DOI)

    ct_mush = fetch_json(MUSHROOM_QUERY)
    ct_bg = fetch_json(BETAGLUCAN_QUERY)

    studies_out: list[dict] = []
    hba1c_primary_count = 0
    completed_hba1c_n_ge_200 = 0

    for s in ct_mush.get("studies", []):
        ps = s["protocolSection"]
        nct = ps["identificationModule"]["nctId"]
        status = ps["statusModule"]["overallStatus"]
        enr = ps.get("designModule", {}).get("enrollmentInfo", {}).get("count")
        prims = [
            o.get("measure", "")
            for o in ps.get("outcomesModule", {}).get("primaryOutcomes", [])
        ]
        intrs = [
            i.get("name", "")
            for i in ps.get("armsInterventionsModule", {}).get("interventions", [])
        ]
        prim_lower = " | ".join(prims).lower()
        is_hba1c = any(k in prim_lower for k in ("hba1c", "hab1c", "glycated hemoglobin", "a1c"))
        if is_hba1c:
            hba1c_primary_count += 1
            if status == "COMPLETED" and isinstance(enr, int) and enr >= 200:
                completed_hba1c_n_ge_200 += 1
        studies_out.append(
            {
                "nct_id": nct,
                "status": status,
                "enrollment": enr,
                "interventions": intrs,
                "primary_outcomes": prims,
                "hba1c_primary": is_hba1c,
            }
        )

    ot = fetch_json(
        "https://api.platform.opentargets.org/api/v4/graphql",
        body={"query": OT_QUERY},
    )["data"]
    t2d = ot["disease"]
    metformin = ot["drug"]
    top_t2d_targets = [
        {"symbol": r["target"]["approvedSymbol"], "score": round(float(r["score"]), 3)}
        for r in t2d["associatedTargets"]["rows"]
    ]

    results = {
        "problem_id": "HLTH-20179",
        "audit_timestamp_utc": queried_at,
        "source_paper_crossref": paper,
        "clinicaltrials_mushroom_diabetes": {
            "total_registered_trials": ct_mush.get("totalCount"),
            "hba1c_primary_trials": hba1c_primary_count,
            "completed_hba1c_trials_n_ge_200": completed_hba1c_n_ge_200,
            "studies": studies_out,
        },
        "clinicaltrials_betaglucan_diabetes_total": ct_bg.get("totalCount"),
        "opentargets_t2d_benchmark": {
            "disease_id": t2d["id"],
            "disease_name": t2d["name"],
            "total_associated_targets": t2d["associatedTargets"]["count"],
            "top_validated_targets": top_t2d_targets,
            "standard_comparator": metformin,
        },
        "key_numbers": {
            "crossref_year": paper["year"],
            "crossref_citations": paper["cited_by_count"],
            "catalog_misclassified_subfield": "Oncology (should be Endocrinology / Diabetes)",
            "catalog_misassigned_tier": "tier2_simulation / docker_benchmark (should be tier3_hybrid_lab)",
            "ctgov_mushroom_diabetes_total_trials": ct_mush.get("totalCount"),
            "ctgov_mushroom_hba1c_primary_trials": hba1c_primary_count,
            "ctgov_mushroom_completed_n_ge_200_hba1c_trials": completed_hba1c_n_ge_200,
            "ctgov_betaglucan_diabetes_total_trials": ct_bg.get("totalCount"),
            "ot_t2d_associated_targets": t2d["associatedTargets"]["count"],
            "ot_metformin_stage": metformin["maximumClinicalStage"],
        },
        "audit_verdict": (
            "SPEC_UNMEASURABLE_AND_MISCLASSIFIED: HLTH-20179 is a 2011 narrative review "
            "misclassified under Oncology and tier2_simulation/docker_benchmark with no "
            f"verifier. Live ClinicalTrials.gov v2 lists only {ct_mush.get('totalCount')} "
            f"medicinal-mushroom diabetes trials ({hba1c_primary_count} HbA1c-primary, "
            f"{completed_hba1c_n_ge_200} completed N>=200 HbA1c RCTs), confirming the need "
            "for a standardized-extract, >=12-week double-blind HbA1c RCT benchmark (HLTH-20179-B1)."
        ),
    }

    print(f"HLTH-20179 Medicinal Mushrooms in Diabetes Baseline Audit ({queried_at})")
    print(f"  Paper: {paper['title']} ({paper['journal']}, {paper['year']}, cites={paper['cited_by_count']})")
    print(f"  ClinicalTrials.gov mushroom+diabetes: total={ct_mush.get('totalCount')}, HbA1c_primary={hba1c_primary_count}, completed_N>=200_HbA1c={completed_hba1c_n_ge_200}")
    print(f"  ClinicalTrials.gov beta-glucan+diabetes: total={ct_bg.get('totalCount')}")
    for st in studies_out:
        print(f"    {st['nct_id']} | {st['status']:18s} | N={str(st['enrollment']):4s} | HbA1c={st['hba1c_primary']} | {st['interventions'][:1]} | {st['primary_outcomes'][:1]}")
    print(f"  Open Targets T2D ({t2d['id']}): {t2d['associatedTargets']['count']} targets; comparator={metformin['name']} ({metformin['maximumClinicalStage']})")

    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-results-hlth20179.json"
    out_path.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"\nWrote {out_path}")

    ok = (
        paper["year"] == 2011
        and ct_mush.get("totalCount", 0) >= 3
        and completed_hba1c_n_ge_200 == 0
        and t2d["associatedTargets"]["count"] > 1000
    )
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
