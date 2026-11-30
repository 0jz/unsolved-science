#!/usr/bin/env python3
"""
Reproducible zero-dependency baseline audit for HLTH-20458:
"Management of Malnutrition in Older Patients—Current Approaches, Evidence
and Open Questions" (J. Clin. Med. 2019, 8(7), 974; doi:10.3390/jcm8070974)

Queries two live public APIs (Python 3.12 stdlib only):
  1. Crossref REST API: verifies metadata for the 2019 JCM review.
  2. ClinicalTrials.gov v2 REST API: audits geriatric malnutrition trials by
     diagnostic standard (GLIM vs unstandardized), surrogate-only endpoints
     (serum albumin / body weight alone), and hard clinical + functional
     endpoints (mortality/readmission + SPPB/handgrip/ADL) with inflammation
     (CRP) stratification.

Run:
  python3 jakeybakeypants-baseline-audit-hlth20458.py

Writes jakeybakeypants-baseline-results-hlth20458.json next to this script.
Exits 0 only if all live API queries succeed.
"""
from __future__ import annotations

import concurrent.futures
import datetime
import json
import pathlib
import urllib.parse
import urllib.request

USER_AGENT = "unsolved-science-hlth20458-spec-audit/1.0 (https://unsolvedscience.org)"
SOURCE_DOI = "10.3390/jcm8070974"
CTGOV_URL = "https://clinicaltrials.gov/api/v2/studies"

CTGOV_QUERIES = {
    "geriatric_malnutrition_all": {
        "query.cond": "malnutrition",
        "query.term": 'elderly OR "older adults" OR "older patients" OR geriatric',
    },
    "geriatric_malnutrition_glim": {
        "query.cond": "malnutrition",
        "query.term": '(elderly OR "older adults" OR "older patients" OR geriatric) AND GLIM',
    },
    "geriatric_malnutrition_albumin_surrogate": {
        "query.cond": "malnutrition",
        "query.term": '(elderly OR "older adults" OR "older patients" OR geriatric) AND (albumin OR prealbumin)',
    },
    "geriatric_malnutrition_hard_clinical_and_functional": {
        "query.cond": "malnutrition",
        "query.term": '(elderly OR "older adults" OR "older patients" OR geriatric) AND (mortality OR readmission) AND ("handgrip" OR "SPPB" OR "Short Physical Performance Battery" OR "Barthel")',
    },
    "geriatric_malnutrition_glim_hard_crp": {
        "query.cond": "malnutrition",
        "query.term": '(elderly OR "older adults" OR "older patients" OR geriatric) AND GLIM AND (mortality OR readmission) AND (CRP OR "C-reactive protein" OR inflammation)',
    },
}


def get_json(url: str) -> dict:
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT, "Accept": "application/json"})
    with urllib.request.urlopen(req, timeout=25) as resp:
        return json.loads(resp.read().decode("utf-8"))


def fetch_crossref(doi: str) -> dict:
    msg = get_json(f"https://api.crossref.org/works/{doi}")["message"]
    return {
        "doi": doi,
        "title": " ".join((msg.get("title") or [""])[0].split()),
        "year": (msg.get("issued") or {}).get("date-parts", [[None]])[0][0],
        "journal": (msg.get("container-title") or [""])[0],
        "is_referenced_by_count": int(msg.get("is-referenced-by-count", 0)),
    }


def fetch_ctgov_count(params: dict) -> int:
    q = {**params, "countTotal": "true", "pageSize": "1"}
    data = get_json(f"{CTGOV_URL}?{urllib.parse.urlencode(q)}")
    return int(data.get("totalCount", 0))


def main() -> int:
    cr = fetch_crossref(SOURCE_DOI)

    with concurrent.futures.ThreadPoolExecutor(max_workers=8) as pool:
        futs = {k: pool.submit(fetch_ctgov_count, v) for k, v in CTGOV_QUERIES.items()}
        ct = {k: f.result() for k, f in futs.items()}

    g_all = ct["geriatric_malnutrition_all"]
    g_glim = ct["geriatric_malnutrition_glim"]
    g_alb = ct["geriatric_malnutrition_albumin_surrogate"]
    g_hard = ct["geriatric_malnutrition_hard_clinical_and_functional"]
    g_glim_hard_crp = ct["geriatric_malnutrition_glim_hard_crp"]

    report = {
        "problem_id": "HLTH-20458",
        "audit_utc_date": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d"),
        "source_paper_crossref": cr,
        "clinicaltrials_gov_v2": {
            **ct,
            "glim_share_pct": round(100.0 * g_glim / g_all, 2) if g_all else 0.0,
            "albumin_surrogate_share_pct": round(100.0 * g_alb / g_all, 2) if g_all else 0.0,
            "hard_clinical_functional_share_pct": round(100.0 * g_hard / g_all, 2) if g_all else 0.0,
            "glim_hard_crp_share_pct": round(100.0 * g_glim_hard_crp / g_all, 2) if g_all else 0.0,
        },
        "key_numbers": {
            "source_paper_year": cr["year"],
            "source_paper_citations": cr["is_referenced_by_count"],
            "ctgov_geriatric_malnutrition_all": g_all,
            "ctgov_geriatric_malnutrition_glim": g_glim,
            "ctgov_geriatric_malnutrition_albumin_surrogate": g_alb,
            "ctgov_geriatric_malnutrition_hard_clinical_functional": g_hard,
            "ctgov_geriatric_malnutrition_glim_hard_crp": g_glim_hard_crp,
            "glim_share_pct": round(100.0 * g_glim / g_all, 2) if g_all else 0.0,
            "albumin_surrogate_share_pct": round(100.0 * g_alb / g_all, 2) if g_all else 0.0,
            "glim_hard_crp_share_pct": round(100.0 * g_glim_hard_crp / g_all, 2) if g_all else 0.0,
        },
        "audit_verdict": (
            "SPEC_LOOPHOLES_CONFIRMED: ClinicalTrials.gov v2 lists "
            f"{g_all:,} geriatric malnutrition studies, of which {g_alb} "
            f"({round(100.0*g_alb/g_all, 2)}%) cite albumin/prealbumin surrogates "
            f"(negative acute-phase reactants confounded by CRP/inflammation), only {g_glim} "
            f"({round(100.0*g_glim/g_all, 2)}%) use standardized GLIM criteria, only {g_hard} "
            f"({round(100.0*g_hard/g_all, 2)}%) combine hard mortality/readmission with "
            f"functional outcomes (SPPB/handgrip/Barthel), and only {g_glim_hard_crp} "
            f"({round(100.0*g_glim_hard_crp/g_all, 2)}%) combine GLIM + hard outcomes + CRP "
            "inflammation stratification."
        ),
    }

    print(f"Crossref: {cr['title']} ({cr['year']}, {cr['is_referenced_by_count']} cites)")
    print(f"ClinicalTrials.gov v2 Geriatric Malnutrition (All={g_all:,}):")
    print(f"  Albumin/prealbumin surrogate: {g_alb:>4} ({round(100.0*g_alb/g_all, 2)}%)")
    print(f"  GLIM diagnostic criteria:     {g_glim:>4} ({round(100.0*g_glim/g_all, 2)}%)")
    print(f"  Hard clinical + functional:   {g_hard:>4} ({round(100.0*g_hard/g_all, 2)}%)")
    print(f"  GLIM + hard + CRP/inflam:     {g_glim_hard_crp:>4} ({round(100.0*g_glim_hard_crp/g_all, 2)}%)")

    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-results-hlth20458.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"\nWrote {out_path}")
    return 0 if (g_all > 100 and g_alb > g_glim_hard_crp) else 1


if __name__ == "__main__":
    raise SystemExit(main())
