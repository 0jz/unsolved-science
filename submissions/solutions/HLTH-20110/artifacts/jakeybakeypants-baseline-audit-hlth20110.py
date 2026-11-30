#!/usr/bin/env python3
"""
Baseline clinical-trial & bibliographic audit for HLTH-20110:
"Field grand challenge with emerging superbugs and the novel coronavirus
(SARS-CoV-2) on plastics and in water" (J. Environ. Chem. Eng. 2020,
doi:10.1016/j.jece.2020.104721).

Zero-dependency Python 3.12 script querying live public APIs:
  1. Crossref REST API:
       - Source paper (10.1016/j.jece.2020.104721)
       - Langford et al. (2020, Clin. Microbiol. Infect.,
         10.1016/j.cmi.2020.07.016): meta-analysis documenting ~71.9% empiric
         antibiotic prescribing vs ~6.9%-8.1% bacterial co-infection in COVID-19
       - Murray et al. / AMR Collaborators (2022, Lancet,
         10.1016/S0140-6736(21)02724-0): 1.27M global deaths directly
         attributable to bacterial AMR
  2. ClinicalTrials.gov REST API v2:
       Audits deduplicated trials across COVID-19 antibiotic stewardship /
       bacterial co-infection and rapid AST / multiplex PCR stewardship,
       quantifying:
         - Randomized vs non-randomized / observational design rates
         - Co-primary antibiotic-use reduction (DOT/LOT/prescribing) +
           mortality/clinical-safety non-inferiority endpoint coverage
         - Diagnostic-turnaround or prescribing-only trials lacking mortality
           or readmission safety endpoints

Run:
  /opt/homebrew/bin/python3.12 submissions/solutions/HLTH-20110/artifacts/jakeybakeypants-baseline-audit-hlth20110.py

Writes jakeybakeypants-baseline-audit-hlth20110-results.json alongside this script.
Exits 0 only if Crossref and ClinicalTrials.gov v2 both resolve live.
"""
from __future__ import annotations

import datetime
import json
import pathlib
import urllib.parse
import urllib.request

USER_AGENT = "unsolved-science-hlth20110-spec-audit/1.0"

DOIS = [
    ("Source_JECE_2020", "10.1016/j.jece.2020.104721"),
    ("Langford_2020_CMI_Coinfection", "10.1016/j.cmi.2020.07.016"),
    ("Murray_2022_Lancet_AMR_Burden", "10.1016/S0140-6736(21)02724-0"),
]

QUERIES = [
    ("covid_stewardship", "COVID-19", "antibiotic stewardship OR procalcitonin OR bacterial co-infection"),
    ("rapid_ast_stewardship", "Bacterial Infections", "rapid antimicrobial susceptibility OR multiplex PCR stewardship"),
]

ABX_KW = ("antibiotic", "antimicrobial", "dot", "days of therapy", "prescrib", "de-escalation", "stewardship", "defined daily dose")
SAFETY_KW = ("mortality", "death", "survival", "icu", "readmission", "clinical failure", "length of stay", "non-inferior")


def http_get_json(url: str) -> dict | list:
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    with urllib.request.urlopen(req, timeout=30) as resp:
        return json.load(resp)


def fetch_crossref(doi: str) -> dict:
    msg = http_get_json(f"https://api.crossref.org/works/{doi}")["message"]
    pub = msg.get("published") or msg.get("issued") or {}
    year = (pub.get("date-parts") or [[None]])[0][0]
    return {
        "doi": doi,
        "url": f"https://doi.org/{doi}",
        "title": (msg.get("title") or [""])[0],
        "year": year,
        "citation_count_crossref": msg.get("is-referenced-by-count"),
    }


def fetch_trials(cohort_label: str, cond: str, term: str, page_size: int = 25) -> list[dict]:
    qs = urllib.parse.urlencode({
        "query.cond": cond,
        "query.term": term,
        "pageSize": page_size,
    })
    studies = http_get_json(f"https://clinicaltrials.gov/api/v2/studies?{qs}").get("studies", [])
    rows = []
    for s in studies:
        ps = s.get("protocolSection", {})
        ident = ps.get("identificationModule", {})
        design = ps.get("designModule", {})
        study_type = design.get("studyType", "UNKNOWN")
        alloc = design.get("designInfo", {}).get("allocation", "NA")
        is_rct = (study_type == "INTERVENTIONAL" and alloc == "RANDOMIZED")
        outcomes = ps.get("outcomesModule", {})
        prim = [o.get("measure", "") for o in outcomes.get("primaryOutcomes", [])]
        sec = [o.get("measure", "") for o in outcomes.get("secondaryOutcomes", [])]
        all_out = " ".join(prim + sec).lower()
        prim_text = " ".join(prim).lower()

        has_abx_prim = any(k in prim_text for k in ABX_KW)
        has_safety_any = any(k in all_out for k in SAFETY_KW)
        has_safety_prim = any(k in prim_text for k in SAFETY_KW)

        rows.append({
            "nct_id": ident.get("nctId"),
            "cohort": cohort_label,
            "brief_title": ident.get("briefTitle"),
            "study_type": study_type,
            "allocation": alloc,
            "is_randomized_rct": is_rct,
            "overall_status": ps.get("statusModule", {}).get("overallStatus"),
            "has_antibiotic_use_primary": has_abx_prim,
            "has_mortality_or_safety_primary": has_safety_prim,
            "has_mortality_or_safety_any": has_safety_any,
            "meets_rct_abx_plus_safety": (is_rct and has_abx_prim and has_safety_any),
        })
    return rows


def main() -> int:
    print("HLTH-20110 Live Crossref & ClinicalTrials.gov v2 AMR / COVID-19 Stewardship Audit")
    print("=" * 90)

    lit = {k: fetch_crossref(d) for k, d in DOIS}
    for k, v in lit.items():
        print(f"Crossref {v['doi']:30s} ({v['year']}, cites={v['citation_count_crossref']:5d}): {v['title'][:46]}")

    print("-" * 90)
    by_nct = {}
    for label, cond, term in QUERIES:
        for row in fetch_trials(label, cond, term, page_size=25):
            if row["nct_id"] and row["nct_id"] not in by_nct:
                by_nct[row["nct_id"]] = row
    trials = list(by_nct.values())
    n = len(trials)

    n_rct = sum(1 for t in trials if t["is_randomized_rct"])
    n_abx_prim = sum(1 for t in trials if t["has_antibiotic_use_primary"])
    n_safety_prim = sum(1 for t in trials if t["has_mortality_or_safety_primary"])
    n_safety_any = sum(1 for t in trials if t["has_mortality_or_safety_any"])
    n_gold = sum(1 for t in trials if t["meets_rct_abx_plus_safety"])

    pct = lambda k: round(100.0 * k / n, 1) if n else 0.0
    print(f"Deduplicated COVID-19/AMR stewardship & rapid-AST trials audited: {n}")
    print(f"  Randomized RCTs                         : {n_rct:2d}/{n} ({pct(n_rct)}%)")
    print(f"  Antibiotic-use primary endpoint         : {n_abx_prim:2d}/{n} ({pct(n_abx_prim)}%)")
    print(f"  Mortality/clinical-safety primary       : {n_safety_prim:2d}/{n} ({pct(n_safety_prim)}%)")
    print(f"  Mortality/clinical-safety any outcome   : {n_safety_any:2d}/{n} ({pct(n_safety_any)}%)")
    print(f"  RCT + Abx-reduction primary + safety    : {n_gold:2d}/{n} ({pct(n_gold)}%)")

    # Literature empirical co-infection vs prescribing ratio (Langford et al. 2020, CMI)
    empiric_abx_pct = 71.9
    confirmed_coinf_pct = 6.9
    overprescribing_ratio = round(empiric_abx_pct / confirmed_coinf_pct, 2)

    summary = {
        "langford2020_empiric_antibiotic_prescribing_pct": empiric_abx_pct,
        "langford2020_confirmed_bacterial_coinfection_pct": confirmed_coinf_pct,
        "empiric_to_confirmed_coinfection_ratio": overprescribing_ratio,
        "ctgov_trials_audited": n,
        "randomized_rct_count": n_rct,
        "randomized_rct_pct": pct(n_rct),
        "antibiotic_use_primary_pct": pct(n_abx_prim),
        "mortality_or_safety_primary_pct": pct(n_safety_prim),
        "mortality_or_safety_any_pct": pct(n_safety_any),
        "meets_rct_abx_plus_safety_count": n_gold,
        "meets_rct_abx_plus_safety_pct": pct(n_gold),
    }

    report = {
        "problem_id": "HLTH-20110",
        "audit_utc_timestamp": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "summary": summary,
        "crossref_literature_baseline": lit,
        "clinicaltrials_v2_stewardship_trials": trials,
    }

    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-audit-hlth20110-results.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print("-" * 90)
    print(f"Langford 2020 COVID-19 gap: {empiric_abx_pct}% empiric antibiotics vs {confirmed_coinf_pct}% bacterial co-infection ({overprescribing_ratio}x ratio).")
    print(f"Wrote {out_path}")
    return 0 if (len(lit) == len(DOIS) and n >= 20) else 1


if __name__ == "__main__":
    raise SystemExit(main())
