#!/usr/bin/env python3
"""
Reproducible zero-dependency baseline & anti-loophole spec audit for HLTH-20119:
"Blast induced brain injuries -- a grand challenge in TBI research"
Source paper: Front. Neurol. 1:1 (2010), doi:10.3389/fneur.2010.00001.

Queries four live public biomedical APIs (Python 3.12 stdlib only):
  1. Crossref REST API: live metadata for the source Frontiers in Neurology editorial
     (doi:10.3389/fneur.2010.00001) plus Mac Donald et al. (NEJM 2011, DTI blast-TBI)
     and Bazarian et al. ALERT-TBI (Lancet Neurol. 2018, GFAP/UCH-L1).
  2. Ensembl REST API + (3) Open Targets Platform v4 GraphQL API: genomic coordinates
     and neurological-disease association scores for five canonical TBI blood/CSF
     biomarkers (GFAP, UCHL1, MAPT, NEFL, S100B).
  4. ClinicalTrials.gov v2 REST API: live counts of all TBI trials vs. blast-TBI
     trials, PTSD co-occurrence/confounding share, objective blast-overpressure
     dosimetry share, and blood/CSF biomarker share.

Run:
  python3 submissions/solutions/HLTH-20119/artifacts/jakeybakeypants-baseline-audit-hlth20119.py

Writes jakeybakeypants-baseline-audit-hlth20119-results.json next to this script.
Standard library only (Python 3.12+). Exits 0 iff all live API audits succeed.
"""
from __future__ import annotations

import datetime
import json
import pathlib
import urllib.parse
import urllib.request
from typing import Any

USER_AGENT = "unsolved-science-hlth20119-spec-audit/1.0"

CROSSREF_DOIS = [
    ("Source paper (2010, Front. Neurol.)", "10.3389/fneur.2010.00001"),
    ("Mac Donald et al. (2011, NEJM DTI)", "10.1056/NEJMoa1008069"),
    ("Bazarian et al. ALERT-TBI (2018, Lancet Neurol.)", "10.1016/S1474-4422(18)30231-X"),
]

BIOMARKERS = ["GFAP", "UCHL1", "MAPT", "NEFL", "S100B"]


def fetch_json(url: str, data: bytes | None = None, headers: dict[str, str] | None = None) -> Any:
    hdrs = {"User-Agent": USER_AGENT, "Accept": "application/json"}
    if headers:
        hdrs.update(headers)
    req = urllib.request.Request(url, data=data, headers=hdrs)
    with urllib.request.urlopen(req, timeout=30) as resp:
        return json.load(resp)


def fetch_crossref(doi: str) -> dict[str, Any]:
    msg = fetch_json(f"https://api.crossref.org/works/{doi}")["message"]
    year = msg.get("published", {}).get("date-parts", [[None]])[0][0]
    return {
        "doi": doi,
        "url": f"https://doi.org/{doi}",
        "year": year,
        "journal": (msg.get("container-title") or [""])[0],
        "title": (msg.get("title") or [""])[0],
        "is_referenced_by_count": msg.get("is-referenced-by-count"),
    }


def fetch_biomarker_evidence(symbol: str) -> dict[str, Any]:
    ens = fetch_json(
        f"https://rest.ensembl.org/lookup/symbol/homo_sapiens/{symbol}?content-type=application/json"
    )
    ens_id = ens["id"]
    gql = """
    query($id: String!) {
      target(ensemblId: $id) {
        id
        approvedSymbol
        associatedDiseases(page: {index: 0, size: 10}) {
          rows {
            disease { id name }
            score
          }
        }
      }
    }
    """
    ot = fetch_json(
        "https://api.platform.opentargets.org/api/v4/graphql",
        data=json.dumps({"query": gql, "variables": {"id": ens_id}}).encode("utf-8"),
        headers={"Content-Type": "application/json"},
    )
    rows = ot["data"]["target"]["associatedDiseases"]["rows"]
    neuro_hits = [
        {"disease_id": r["disease"]["id"], "disease_name": r["disease"]["name"], "score": round(r["score"], 4)}
        for r in rows
        if any(k in r["disease"]["name"].lower() for k in ("brain", "neuro", "alzheimer", "dementia", "parkinson", "sclerosis", "charcot", "alexander", "tau", "injury"))
    ]
    top_hit = neuro_hits[0] if neuro_hits else (
        {"disease_id": rows[0]["disease"]["id"], "disease_name": rows[0]["disease"]["name"], "score": round(rows[0]["score"], 4)}
        if rows else None
    )
    return {
        "symbol": symbol,
        "ensembl_id": ens_id,
        "chromosome": str(ens.get("seq_region_name")),
        "top_neuro_association": top_hit,
        "neuro_hits_in_top10": len(neuro_hits),
    }


def ctgov_count(term: str, cond: str | None = None) -> int:
    params: dict[str, str] = {
        "query.term": term,
        "countTotal": "true",
        "pageSize": "1",
    }
    if cond:
        params["query.cond"] = cond
    qs = urllib.parse.urlencode(params)
    data = fetch_json(f"https://clinicaltrials.gov/api/v2/studies?{qs}")
    return int(data.get("totalCount", 0))


def main() -> int:
    print("=" * 84)
    print("HLTH-20119 SPEC AUDIT · CROSSREF, ENSEMBL, OPEN TARGETS & CLINICALTRIALS.GOV")
    print("=" * 84)

    lit = []
    for label, doi in CROSSREF_DOIS:
        m = fetch_crossref(doi)
        m["citation_label"] = label
        lit.append(m)
        print(f"  {label:48s} | {m['year']} | cites={m['is_referenced_by_count']:4d}")

    print("-" * 84)
    print("CANONICAL TBI BLOOD/CSF BIOMARKERS (ENSEMBL REST + OPEN TARGETS v4)")
    marker_rows = []
    for g in BIOMARKERS:
        rec = fetch_biomarker_evidence(g)
        marker_rows.append(rec)
        top = rec["top_neuro_association"]
        print(
            f"  {g:6s} | {rec['ensembl_id']} | chr{rec['chromosome']:2s} | "
            f"top_neuro={top['disease_name'][:34]} (score={top['score']:.4f})"
        )

    print("-" * 84)
    print("CLINICALTRIALS.GOV v2 TBI vs. BLAST-TBI LANDSCAPE")
    n_tbi = ctgov_count('"traumatic brain injury"')
    n_blast_tbi = ctgov_count('blast AND "traumatic brain injury"')
    n_blast_ptsd = ctgov_count('blast AND "traumatic brain injury" AND (PTSD OR "post-traumatic stress")')
    n_blast_dosim = ctgov_count('blast AND "traumatic brain injury" AND (overpressure OR "blast pressure" OR dosimetry OR "blast gauge")')
    n_blast_bio = ctgov_count('blast AND "traumatic brain injury" AND (GFAP OR "UCH-L1" OR UCHL1 OR NfL OR NEFL OR tau OR S100B)')

    blast_share_pct = round(100.0 * n_blast_tbi / max(n_tbi, 1), 2)
    ptsd_confound_pct = round(100.0 * n_blast_ptsd / max(n_blast_tbi, 1), 2)
    dosim_pct = round(100.0 * n_blast_dosim / max(n_blast_tbi, 1), 2)
    bio_pct = round(100.0 * n_blast_bio / max(n_blast_tbi, 1), 2)

    print(f"  All TBI studies: {n_tbi:5d} | Blast-TBI studies: {n_blast_tbi:4d} ({blast_share_pct:.2f}% of TBI)")
    print(f"    Blast-TBI co-mentioning PTSD:                  {n_blast_ptsd:4d} ({ptsd_confound_pct:.1f}%)")
    print(f"    Blast-TBI mentioning overpressure dosimetry:   {n_blast_dosim:4d} ({dosim_pct:.1f}%)")
    print(f"    Blast-TBI mentioning blood/CSF TBI biomarkers: {n_blast_bio:4d} ({bio_pct:.1f}%)")

    report = {
        "audit_date_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d"),
        "problem_id": "HLTH-20119",
        "crossref_literature": lit,
        "tbi_biomarkers": marker_rows,
        "clinicaltrials_blast_tbi_landscape": {
            "all_tbi_studies": n_tbi,
            "blast_tbi_studies": n_blast_tbi,
            "blast_share_of_tbi_pct": blast_share_pct,
            "blast_tbi_with_ptsd_mention": n_blast_ptsd,
            "blast_tbi_ptsd_confound_pct": ptsd_confound_pct,
            "blast_tbi_with_overpressure_dosimetry": n_blast_dosim,
            "blast_tbi_dosimetry_pct": dosim_pct,
            "blast_tbi_with_fluid_biomarkers": n_blast_bio,
            "blast_tbi_biomarker_pct": bio_pct,
        },
    }

    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-audit-hlth20119-results.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out_path}")
    return 0 if (len(marker_rows) == len(BIOMARKERS) and n_blast_tbi > 0) else 1


if __name__ == "__main__":
    raise SystemExit(main())
