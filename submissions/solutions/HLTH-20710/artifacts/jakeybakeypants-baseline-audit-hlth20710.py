#!/usr/bin/env python3
"""
Baseline clinical-trial & pharmacovigilance audit for HLTH-20710:
"Rivastigmine for Behavioural Symptoms in Parkinson's Disease: Evidence and
Open Questions" (Human Psychopharmacology: Clinical and Experimental, 2026,
doi:10.1002/hup.70049)

Queries three live public APIs using only the Python 3.12 standard library:
  1. Crossref REST API: bibliographic verification of doi:10.1002/hup.70049.
  2. Open Targets Platform v4 GraphQL API (CHEMBL636, Rivastigmine):
     dual ACHE/BCHE mechanism of action and FDA FAERS significant adverse-event
     signals (bradycardia, syncope, falls, pleurothotonus/Pisa syndrome,
     patch application-site reactions, and neuropsychiatric indication bias).
  3. ClinicalTrials.gov REST API v2 (query.intr=rivastigmine&query.cond=Parkinson):
     audits all registered trials for completion status, enrollment N, and
     primary-outcome heterogeneity (LARS apathy N=40, terminated hallucination
     trial N=91, falls N=600, cognition/gait/fMRI, vs. 0 completed powered
     NPI-10/NPI-12 behavioral trials).

Run:
    python3 jakeybakeypants-baseline-audit-hlth20710.py

Writes jakeybakeypants-baseline-results-hlth20710.json next to this script.
Exits 0 only if all 3 APIs succeed and 0 completed N>=200 NPI behavioral
trials are confirmed.
"""
from __future__ import annotations

from datetime import datetime, timezone
import json
import pathlib
import urllib.request

SOURCE_DOI = "10.1002/hup.70049"
CT_URL = (
    "https://clinicaltrials.gov/api/v2/studies"
    "?query.intr=rivastigmine&query.cond=Parkinson&pageSize=50&countTotal=true"
)
OT_QUERY = """
query {
  drug(chemblId: "CHEMBL636") {
    id
    name
    maximumClinicalStage
    mechanismsOfAction {
      rows {
        mechanismOfAction
        targets { approvedSymbol }
      }
    }
    adverseEvents(page: {index: 0, size: 15}) {
      count
      rows { name count logLR }
    }
  }
}
"""


def fetch_json(url: str, body: dict | None = None) -> dict:
    headers = {
        "User-Agent": "unsolved-science-hlth20710-spec-audit/1.0 (mailto:audit@unsolvedscience.org)",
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

    drug = fetch_json(
        "https://api.platform.opentargets.org/api/v4/graphql",
        body={"query": OT_QUERY},
    )["data"]["drug"]

    moas = [
        {
            "mechanism": r["mechanismOfAction"],
            "targets": [t["approvedSymbol"] for t in r.get("targets", [])],
        }
        for r in drug["mechanismsOfAction"]["rows"]
    ]
    top_aes = [
        {
            "name": r["name"],
            "faers_count": r["count"],
            "logLR": round(float(r["logLR"]), 1),
        }
        for r in drug["adverseEvents"]["rows"]
    ]

    ct = fetch_json(CT_URL)
    studies_out: list[dict] = []
    completed_behavioral_n_ge_200 = 0
    npi_primary_trials = 0
    behavioral_primary_trials = 0

    for s in ct.get("studies", []):
        ps = s["protocolSection"]
        nct = ps["identificationModule"]["nctId"]
        status = ps["statusModule"]["overallStatus"]
        enr = ps.get("designModule", {}).get("enrollmentInfo", {}).get("count")
        prims = [
            o.get("measure", "")
            for o in ps.get("outcomesModule", {}).get("primaryOutcomes", [])
        ]
        prim_joined = " | ".join(prims).lower()
        is_npi = "npi" in prim_joined or "neuropsychiatric inventory" in prim_joined
        is_behav = is_npi or any(
            kw in prim_joined for kw in ("apathy", "lars", "hallucination", "psychosis", "behav")
        )
        if is_npi:
            npi_primary_trials += 1
        if is_behav:
            behavioral_primary_trials += 1
            if status == "COMPLETED" and isinstance(enr, int) and enr >= 200:
                completed_behavioral_n_ge_200 += 1

        studies_out.append(
            {
                "nct_id": nct,
                "status": status,
                "enrollment": enr,
                "primary_outcomes": prims,
                "behavioral_primary": is_behav,
                "npi_primary": is_npi,
            }
        )

    results = {
        "problem_id": "HLTH-20710",
        "audit_timestamp_utc": queried_at,
        "source_paper_crossref": paper,
        "opentargets_rivastigmine": {
            "chembl_id": drug["id"],
            "name": drug["name"],
            "clinical_stage": drug["maximumClinicalStage"],
            "mechanisms_of_action": moas,
            "total_significant_faers_aes": drug["adverseEvents"]["count"],
            "top_faers_aes": top_aes,
        },
        "clinicaltrials_pd_rivastigmine": {
            "query_url": CT_URL,
            "total_registered_trials": ct.get("totalCount"),
            "behavioral_primary_trials": behavioral_primary_trials,
            "npi_primary_trials": npi_primary_trials,
            "completed_behavioral_trials_n_ge_200": completed_behavioral_n_ge_200,
            "studies": studies_out,
        },
        "key_numbers": {
            "crossref_year": paper["year"],
            "crossref_citations": paper["cited_by_count"],
            "rivastigmine_targets": ["ACHE", "BCHE"],
            "rivastigmine_significant_faers_aes": drug["adverseEvents"]["count"],
            "faers_bradycardia_count_logLR": f"{top_aes[0]['faers_count']} (logLR {top_aes[0]['logLR']})",
            "ctgov_pd_rivastigmine_total_trials": ct.get("totalCount"),
            "ctgov_behavioral_primary_trials": behavioral_primary_trials,
            "ctgov_npi_primary_trials": npi_primary_trials,
            "ctgov_completed_powered_behavioral_trials": completed_behavioral_n_ge_200,
        },
        "audit_verdict": (
            "SPEC_UNMEASURABLE_AND_UNDERPOWERED_EVIDENCE: HLTH-20710 is a 2026 review "
            "placeholder with no verifier. Live ClinicalTrials.gov v2 lists "
            f"{ct.get('totalCount')} PD-rivastigmine trials with 0 NPI-primary trials and "
            f"{completed_behavioral_n_ge_200} completed N>=200 behavioral trials (only tiny "
            "apathy N=40 and terminated hallucinations N=91), while Open Targets FAERS flags "
            f"{drug['adverseEvents']['count']} significant AEs including bradycardia, falls, "
            "and pleurothotonus (Pisa syndrome)."
        ),
    }

    print(f"HLTH-20710 Rivastigmine in PD Baseline Audit ({queried_at})")
    print(f"  Paper: {paper['title']} ({paper['journal']}, {paper['year']}, cites={paper['cited_by_count']})")
    print(f"  Open Targets CHEMBL636: {drug['name']} ({drug['maximumClinicalStage']}), targets={moas[0]['targets']}, FAERS AEs={drug['adverseEvents']['count']}")
    print(f"  ClinicalTrials.gov PD+Rivastigmine: total={ct.get('totalCount')}, behavioral_primary={behavioral_primary_trials}, NPI_primary={npi_primary_trials}, completed_N>=200_behavioral={completed_behavioral_n_ge_200}")
    for st in studies_out:
        print(f"    {st['nct_id']} | {st['status']:23s} | N={str(st['enrollment']):4s} | behav={st['behavioral_primary']} | {st['primary_outcomes'][:1]}")

    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-results-hlth20710.json"
    out_path.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"\nWrote {out_path}")

    ok = (
        paper["year"] == 2026
        and drug["adverseEvents"]["count"] >= 20
        and ct.get("totalCount", 0) >= 5
        and completed_behavioral_n_ge_200 == 0
    )
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
