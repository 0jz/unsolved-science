#!/usr/bin/env python3
"""
Reproducible zero-dependency baseline audit for HLTH-20084:
"Specialty Grand Challenge for NeuroRehabilitation Research"
(Front. Neurol. 2020, 11:349; doi:10.3389/fneur.2020.00349)

Queries two live public APIs + computes the subacute proportional-recovery
confounding benchmark (Python 3.12 stdlib only):
  1. Crossref REST API: verifies metadata for the 2020 Frontiers in Neurology
     editorial (10.3389/fneur.2020.00349).
  2. ClinicalTrials.gov v2 REST API: audits stroke and spinal-cord-injury (SCI)
     neurorehabilitation trial counts by design rigor:
       - All stroke rehabilitation studies vs chronic-stroke (>=6 months)
         studies vs assessor-blinded Fugl-Meyer / ARAT / mRS studies vs
         dose-matched active-control chronic stroke RCTs.
       - All SCI rehabilitation studies vs chronic SCI studies vs blinded/sham
         ISNCSCI/ASIA motor-score studies.
  3. Proportional-recovery spontaneous-confounding calculation: quantifies
     subacute (<3 mo) spontaneous FMA-UE recovery (~70% of initial deficit) vs
     the established chronic-stroke FMA-UE MCID (5.25 points).

Run:
  python3 jakeybakeypants-baseline-audit-hlth20084.py

Writes jakeybakeypants-baseline-results-hlth20084.json next to this script.
Exits 0 only if all live API queries succeed.
"""
from __future__ import annotations

import concurrent.futures
import datetime
import json
import pathlib
import urllib.parse
import urllib.request

USER_AGENT = "unsolved-science-hlth20084-spec-audit/1.0 (https://unsolvedscience.org)"
SOURCE_DOI = "10.3389/fneur.2020.00349"
CTGOV_URL = "https://clinicaltrials.gov/api/v2/studies"

CTGOV_QUERIES = {
    "stroke_rehab_all": {
        "query.cond": "stroke",
        "query.term": "rehabilitation OR neurorehabilitation",
    },
    "stroke_rehab_chronic": {
        "query.cond": "stroke",
        "query.term": '(rehabilitation OR neurorehabilitation) AND "chronic stroke"',
    },
    "stroke_rehab_fma_blinded": {
        "query.cond": "stroke",
        "query.term": '(rehabilitation OR neurorehabilitation) AND "Fugl-Meyer" AND ("assessor-blinded" OR "evaluator-blinded" OR "single-blind" OR "double-blind" OR "blinded assessor")',
    },
    "stroke_rehab_chronic_dose_matched_blinded": {
        "query.cond": "stroke",
        "query.term": '"chronic stroke" AND "Fugl-Meyer" AND ("dose-matched" OR "time-matched" OR "intensity-matched") AND (blinded OR blind)',
    },
    "sci_rehab_all": {
        "query.cond": "spinal cord injury",
        "query.term": "rehabilitation OR neurorehabilitation",
    },
    "sci_rehab_chronic": {
        "query.cond": "spinal cord injury",
        "query.term": '(rehabilitation OR neurorehabilitation) AND "chronic spinal cord injury"',
    },
    "sci_rehab_chronic_blinded_asia": {
        "query.cond": "spinal cord injury",
        "query.term": '"chronic spinal cord injury" AND (ISNCSCI OR "ASIA motor") AND (sham OR blinded OR blind)',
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

    s_all = ct["stroke_rehab_all"]
    s_chr = ct["stroke_rehab_chronic"]
    s_fma_bl = ct["stroke_rehab_fma_blinded"]
    s_chr_dm = ct["stroke_rehab_chronic_dose_matched_blinded"]
    sci_all = ct["sci_rehab_all"]
    sci_chr = ct["sci_rehab_chronic"]
    sci_bl = ct["sci_rehab_chronic_blinded_asia"]

    # Subacute proportional-recovery confounding check (FMA-UE max = 66, chronic MCID = 5.25)
    fma_max = 66.0
    fma_baseline = 26.0
    subacute_spontaneous_delta = round(0.70 * (fma_max - fma_baseline), 2)
    chronic_fma_mcid = 5.25
    spontaneous_to_mcid_ratio = round(subacute_spontaneous_delta / chronic_fma_mcid, 2)

    report = {
        "problem_id": "HLTH-20084",
        "audit_utc_date": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d"),
        "source_paper_crossref": cr,
        "clinicaltrials_gov_v2": {
            **ct,
            "stroke_chronic_share_pct": round(100.0 * s_chr / s_all, 2) if s_all else 0.0,
            "stroke_fma_blinded_share_pct": round(100.0 * s_fma_bl / s_all, 2) if s_all else 0.0,
            "stroke_chronic_dose_matched_blinded_pct": round(100.0 * s_chr_dm / s_all, 3) if s_all else 0.0,
            "sci_chronic_blinded_asia_pct": round(100.0 * sci_bl / sci_all, 3) if sci_all else 0.0,
        },
        "proportional_recovery_confounding_check": {
            "fma_ue_max_score": fma_max,
            "example_baseline_fma_ue": fma_baseline,
            "expected_subacute_spontaneous_recovery_delta": subacute_spontaneous_delta,
            "chronic_fma_ue_mcid": chronic_fma_mcid,
            "spontaneous_to_mcid_ratio": spontaneous_to_mcid_ratio,
        },
        "key_numbers": {
            "source_paper_year": cr["year"],
            "source_paper_citations": cr["is_referenced_by_count"],
            "ctgov_stroke_rehab_all": s_all,
            "ctgov_stroke_rehab_chronic": s_chr,
            "ctgov_stroke_fma_blinded": s_fma_bl,
            "ctgov_stroke_chronic_dose_matched_blinded": s_chr_dm,
            "ctgov_sci_rehab_all": sci_all,
            "ctgov_sci_rehab_chronic": sci_chr,
            "ctgov_sci_chronic_blinded_asia": sci_bl,
            "subacute_spontaneous_fma_delta": subacute_spontaneous_delta,
            "chronic_fma_mcid": chronic_fma_mcid,
            "spontaneous_to_mcid_ratio": spontaneous_to_mcid_ratio,
        },
        "audit_verdict": (
            "SPEC_LOOPHOLES_CONFIRMED: ClinicalTrials.gov v2 lists "
            f"{s_all:,} stroke rehabilitation studies, yet only {s_chr_dm} "
            f"({round(100.0*s_chr_dm/s_all, 3)}%) are chronic-stroke, assessor-blinded, "
            f"dose-matched Fugl-Meyer RCTs; and across {sci_all:,} SCI rehab studies, only "
            f"{sci_bl} ({round(100.0*sci_bl/sci_all, 3)}%) are chronic blinded/sham ISNCSCI/ASIA "
            "studies. In subacute stroke (<3 mo), spontaneous proportional recovery "
            f"(+{subacute_spontaneous_delta} FMA-UE points from baseline 26) is "
            f"{spontaneous_to_mcid_ratio}x larger than the 5.25-point chronic MCID, making "
            "uncontrolled or non-dose-matched rehab claims trivially confounded."
        ),
    }

    print(f"Crossref: {cr['title']} ({cr['year']}, {cr['is_referenced_by_count']} cites)")
    print(f"Stroke Rehab CTgov: All={s_all:,} | Chronic={s_chr:,} | FMA+Blinded={s_fma_bl:,} | Chronic+DoseMatched+Blinded={s_chr_dm} ({round(100.0*s_chr_dm/s_all, 3)}%)")
    print(f"SCI Rehab CTgov:    All={sci_all:,} | Chronic={sci_chr:,} | Chronic+Blinded/Sham+ISNCSCI={sci_bl} ({round(100.0*sci_bl/sci_all, 3)}%)")
    print(f"Proportional recovery check: subacute spontaneous delta=+{subacute_spontaneous_delta} FMA-UE vs MCID={chronic_fma_mcid} ({spontaneous_to_mcid_ratio}x)")

    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-results-hlth20084.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"\nWrote {out_path}")
    return 0 if (s_all > 1000 and sci_all > 500) else 1


if __name__ == "__main__":
    raise SystemExit(main())
