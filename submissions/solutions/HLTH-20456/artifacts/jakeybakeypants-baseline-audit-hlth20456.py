#!/usr/bin/env python3
"""
Baseline dental-implant clinical-trial & literature audit for HLTH-20456
("Osseointegration of titanium, titanium alloy and zirconia dental
implants: current knowledge and open questions", Periodontol. 2000
73(1):22-40, 2017 [online 2016], doi:10.1111/prd.12179).

Why this baseline audit is needed:
  The catalog statement ("Peer-reviewed open frontier (2016, 701 citations)
  in Medicine & Clinical Sciences > Dentistry & Oral Health. Ready for
  anti-loophole formalization, benchmarking, or verifiable breakthroughs.")
  is a comprehensive review naming zero falsifiable hypothesis, implant
  architecture (1-piece vs. 2-piece zirconia, Ti-6Al-4V / Ti-Zr alloy vs.
  cpTi), surface-topography/aging-degradation standard (ISO 13356 /
  low-temperature degradation [LTD]), follow-up horizon (>= 5-10 yr),
  marginal bone loss (MBL) or fracture ceiling, or randomized clinical
  endpoint, and verifiers/pending/hlth-20456 does not exist. Under this
  wording, short-term (< 12-week) animal bone-to-implant contact (BIC)
  histomorphometry, 1-year single-arm zirconia survival series, or in-vitro
  osteoblast-adhesion assays could falsely claim a "solution".

This zero-dependency (Python 3.12 stdlib only) script queries three live
public APIs:
  1. Crossref REST API (doi:10.1111/prd.12179).
  2. ClinicalTrials.gov v2 REST API: interventional titanium vs. zirconia
     dental implant trials, head-to-head zirconia-vs-titanium RCTs, and
     >= 5-year head-to-head RCTs.
  3. NCBI PubMed E-utilities (db=pubmed): total zirconia osseointegration /
     BIC papers vs. human Randomized Controlled Trials, quantifying
     animal-surrogate dominance.

Run:
  python3 jakeybakeypants-baseline-audit-hlth20456.py

Writes jakeybakeypants-baseline-results-hlth20456.json next to this script.
Exits 0 only if all 3 API sources succeed.
"""
from __future__ import annotations

import datetime
import json
import pathlib
import time
import urllib.parse
import urllib.request

SOURCE_DOI = "10.1111/prd.12179"

HEADERS = {
    "User-Agent": "unsolved-science-hlth20456-audit/1.0",
    "Accept": "application/json",
}


def get_json(url: str) -> dict:
    req = urllib.request.Request(url, headers=HEADERS)
    with urllib.request.urlopen(req, timeout=30) as resp:
        return json.loads(resp.read().decode("utf-8"))


def fetch_crossref(doi: str) -> dict:
    m = get_json(f"https://api.crossref.org/works/{doi}")["message"]
    return {
        "doi": doi,
        "title": (m.get("title") or [""])[0],
        "authors": [
            f"{a.get('given', '')} {a.get('family', '')}".strip()
            for a in m.get("author", [])
        ],
        "journal": (m.get("container-title") or [""])[0],
        "volume": str(m.get("volume", "")),
        "issue": str(m.get("issue", "")),
        "page": str(m.get("page", "")),
        "year": m.get("published", {}).get("date-parts", [[None]])[0][0],
        "cited_by_count_crossref": int(m.get("is-referenced-by-count", 0)),
    }


def fetch_ctgov_count(term: str, adv: str = "AREA[StudyType]INTERVENTIONAL") -> int:
    url = "https://clinicaltrials.gov/api/v2/studies?" + urllib.parse.urlencode(
        {"query.term": term, "filter.advanced": adv, "countTotal": "true", "pageSize": 1}
    )
    return int(get_json(url).get("totalCount", 0))


def fetch_pubmed_count(term: str) -> int:
    url = "https://eutils.ncbi.nlm.nih.gov/entrez/eutils/esearch.fcgi?" + urllib.parse.urlencode(
        {"db": "pubmed", "term": term, "retmode": "json", "retmax": 0}
    )
    return int(get_json(url)["esearchresult"]["count"])


def main() -> int:
    audit_utc = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    source_meta = fetch_crossref(SOURCE_DOI)

    ti_all = fetch_ctgov_count('"titanium" AND "dental implant"')
    zr_all = fetch_ctgov_count('"zirconia" AND "dental implant"')
    zr_vs_ti_rct = fetch_ctgov_count(
        '"zirconia" AND "titanium" AND "dental implant"',
        "AREA[StudyType]INTERVENTIONAL AND AREA[DesignAllocation]RANDOMIZED",
    )
    zr_vs_ti_5yr = fetch_ctgov_count(
        '"zirconia" AND "titanium" AND "dental implant" AND ("5 years" OR "5-year" OR "60 months" OR "10 years")',
        "AREA[StudyType]INTERVENTIONAL AND AREA[DesignAllocation]RANDOMIZED",
    )
    zr_mbl_frac = fetch_ctgov_count(
        '"zirconia" AND "dental implant" AND ("marginal bone" OR fracture OR peri-implantitis)'
    )

    pm_zr_osseo_all = fetch_pubmed_count('zirconia AND "dental implant" AND osseointegration')
    time.sleep(0.35)
    pm_zr_osseo_animal = fetch_pubmed_count(
        'zirconia AND "dental implant" AND osseointegration AND Animals[mh] NOT Humans[mh]'
    )
    time.sleep(0.35)
    pm_zr_osseo_rct = fetch_pubmed_count(
        'zirconia AND "dental implant" AND osseointegration AND "Randomized Controlled Trial"[pt]'
    )

    pct_5yr_rct = round(100.0 * zr_vs_ti_5yr / zr_vs_ti_rct, 2) if zr_vs_ti_rct > 0 else 0.0
    pct_pm_rct = round(100.0 * pm_zr_osseo_rct / pm_zr_osseo_all, 2) if pm_zr_osseo_all > 0 else 0.0
    pct_pm_animal = round(100.0 * pm_zr_osseo_animal / pm_zr_osseo_all, 2) if pm_zr_osseo_all > 0 else 0.0

    print("ClinicalTrials.gov v2 Dental Implant Audit:")
    print(f"  Titanium interventional trials:              {ti_all}")
    print(f"  Zirconia interventional trials:              {zr_all}")
    print(f"  Head-to-head Zirconia vs Titanium RCTs:      {zr_vs_ti_rct}")
    print(f"  Head-to-head >=5-year RCTs:                  {zr_vs_ti_5yr} ({pct_5yr_rct}% of head-to-head RCTs)")
    print(f"  Zirconia MBL/fracture/peri-implantitis:      {zr_mbl_frac}")
    print("\nPubMed Zirconia Osseointegration Evidence Audit:")
    print(f"  Total zirconia osseointegration papers:      {pm_zr_osseo_all}")
    print(f"  Animal-only (non-human) papers:              {pm_zr_osseo_animal} ({pct_pm_animal}%)")
    print(f"  Human Randomized Controlled Trials:          {pm_zr_osseo_rct} ({pct_pm_rct}%)")

    key_numbers = {
        "ctgov_titanium_implant_trials": ti_all,
        "ctgov_zirconia_implant_trials": zr_all,
        "ctgov_zirconia_vs_titanium_rcts": zr_vs_ti_rct,
        "ctgov_zirconia_vs_titanium_5yr_rcts": zr_vs_ti_5yr,
        "ctgov_pct_head_to_head_rcts_ge_5yr": pct_5yr_rct,
        "ctgov_zirconia_mbl_fracture_trials": zr_mbl_frac,
        "pubmed_zirconia_osseointegration_total": pm_zr_osseo_all,
        "pubmed_zirconia_osseointegration_animal_only": pm_zr_osseo_animal,
        "pubmed_zirconia_osseointegration_animal_only_pct": pct_pm_animal,
        "pubmed_zirconia_osseointegration_human_rcts": pm_zr_osseo_rct,
        "pubmed_zirconia_osseointegration_human_rct_pct": pct_pm_rct,
        "source_paper_year": source_meta["year"],
        "source_paper_crossref_citations": source_meta["cited_by_count_crossref"],
        "benchmark_pass": (
            f"NOT MET (baseline audit only): ClinicalTrials.gov v2 documents {zr_vs_ti_rct} randomized "
            f"head-to-head zirconia vs. titanium dental implant RCTs (out of {zr_all} zirconia and {ti_all} "
            f"titanium trials), of which only {zr_vs_ti_5yr} ({pct_5yr_rct}%) specifies >=5-year follow-up; "
            f"on PubMed, only {pm_zr_osseo_rct}/{pm_zr_osseo_all} ({pct_pm_rct}%) zirconia osseointegration "
            f"papers are human RCTs vs. {pm_zr_osseo_animal} ({pct_pm_animal}%) animal-only studies. Without "
            ">=5-10 year non-inferiority implant survival, marginal bone loss (MBL), mechanical fracture, and "
            "ISO 13356 aging-fatigue standards, HLTH-20456 remains unmeasurable as written."
        ),
    }

    results = {
        "problem_id": "HLTH-20456",
        "source_paper": source_meta,
        "audit_timestamp_utc": audit_utc,
        "data_sources": {
            "crossref": f"https://api.crossref.org/works/{SOURCE_DOI}",
            "clinicaltrials_v2": "https://clinicaltrials.gov/api/v2/studies",
            "pubmed_esearch": "https://eutils.ncbi.nlm.nih.gov/entrez/eutils/esearch.fcgi?db=pubmed",
        },
        "key_numbers": key_numbers,
        "clinical_trials": {
            "titanium_interventional": ti_all,
            "zirconia_interventional": zr_all,
            "zirconia_vs_titanium_rct": zr_vs_ti_rct,
            "zirconia_vs_titanium_5yr_rct": zr_vs_ti_5yr,
            "zirconia_mbl_fracture": zr_mbl_frac,
        },
        "pubmed_evidence": {
            "total": pm_zr_osseo_all,
            "animal_only": pm_zr_osseo_animal,
            "human_rcts": pm_zr_osseo_rct,
        },
    }

    out = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-results-hlth20456.json"
    out.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"\nWrote {out}")
    print(f"Summary: {key_numbers['benchmark_pass']}")
    ok = ti_all > 0 and zr_all > 0 and pm_zr_osseo_all > 0
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
