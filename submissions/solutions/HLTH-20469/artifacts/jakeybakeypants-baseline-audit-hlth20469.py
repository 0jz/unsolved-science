#!/usr/bin/env python3
"""
Baseline clinical-trial & bibliographic audit for HLTH-20469:
"New and Emerging Strategies in Platelet-Rich Plasma Application in
Musculoskeletal Regenerative Procedures: General Overview on Still Open
Questions and Outlook" (BioMed Res. Int. 2015, doi:10.1155/2015/846045).

Zero-dependency Python 3.12 script querying live public APIs:
  1. Crossref REST API:
       - Source review (10.1155/2015/846045)
       - Bennell et al. (2021, JAMA, 10.1001/jama.2021.19415): RESTORE knee OA
         saline-controlled RCT (null vs saline placebo at 12 months)
       - Paget et al. (2021, JAMA, 10.1001/jama.2021.16602): PRIMA ankle OA
         saline-controlled RCT (null vs saline placebo)
       - Kearney et al. (2021, JAMA, 10.1001/jama.2021.6986): Achilles
         tendinopathy sham-controlled RCT (null vs sham injection)
  2. ClinicalTrials.gov REST API v2:
       Audits deduplicated musculoskeletal PRP clinical trials across knee OA,
       tendinopathy, and rotator cuff tear, quantifying:
         - Open-label (masking=NONE) vs double/triple/quadruple blinded rates
         - Saline/sham/placebo comparator rates
         - Explicit leukocyte (LP-PRP/LR-PRP) and platelet-concentration /
           PAW/DEPA specification rates in registered intervention descriptions

Run:
  /opt/homebrew/bin/python3.12 submissions/solutions/HLTH-20469/artifacts/jakeybakeypants-baseline-audit-hlth20469.py

Writes jakeybakeypants-baseline-audit-hlth20469-results.json alongside this script.
Exits 0 only if Crossref and ClinicalTrials.gov v2 both resolve live.
"""
from __future__ import annotations

import datetime
import json
import pathlib
import urllib.parse
import urllib.request

USER_AGENT = "unsolved-science-hlth20469-spec-audit/1.0"

DOIS = [
    ("Source_BioMedResInt_2015", "10.1155/2015/846045"),
    ("Bennell_2021_JAMA_RESTORE_KneeOA", "10.1001/jama.2021.19415"),
    ("Paget_2021_JAMA_PRIMA_AnkleOA", "10.1001/jama.2021.16602"),
    ("Kearney_2021_JAMA_Achilles", "10.1001/jama.2021.6986"),
]

QUERIES = [
    ("knee_oa", "Platelet-Rich Plasma", "Knee Osteoarthritis"),
    ("tendinopathy", "Platelet-Rich Plasma", "Tendinopathy"),
    ("rotator_cuff", "Platelet-Rich Plasma", "Rotator Cuff"),
]

SHAM_KW = ("saline", "placebo", "sham", "normal saline", "sodium chloride")
LEUKOCYTE_KW = ("leukocyte", "leucocyte", "lp-prp", "lr-prp", "l-prp", "p-prp", "white blood")
DOSE_KW = ("paw", "depa", "platelet count", "platelet concentration", "fold", "x baseline", "billion", "10^9", "10^6")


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


def fetch_prp_trials(indication_label: str, intr: str, cond: str, page_size: int = 20) -> list[dict]:
    qs = urllib.parse.urlencode({
        "query.intr": intr,
        "query.cond": cond,
        "filter.overallStatus": "COMPLETED,RECRUITING,ACTIVE_NOT_RECRUITING,TERMINATED",
        "pageSize": page_size,
    })
    studies = http_get_json(f"https://clinicaltrials.gov/api/v2/studies?{qs}").get("studies", [])
    rows = []
    for s in studies:
        ps = s.get("protocolSection", {})
        ident = ps.get("identificationModule", {})
        design = ps.get("designModule", {})
        if design.get("studyType") != "INTERVENTIONAL":
            continue
        masking = design.get("designInfo", {}).get("maskingInfo", {}).get("masking", "UNKNOWN")
        alloc = design.get("designInfo", {}).get("allocation", "UNKNOWN")
        arms_mod = ps.get("armsInterventionsModule", {})
        arm_text = " ".join(
            f"{a.get('label', '')} {a.get('type', '')} {a.get('description', '')}"
            for a in arms_mod.get("armGroups", [])
        ).lower()
        intr_text = " ".join(
            f"{i.get('name', '')} {i.get('description', '')}"
            for i in arms_mod.get("interventions", [])
        ).lower()
        combined = f"{arm_text} {intr_text}"

        is_blinded = masking in {"DOUBLE", "TRIPLE", "QUADRUPLE"}
        has_sham = any(k in combined for k in SHAM_KW)
        specifies_leukocyte = any(k in combined for k in LEUKOCYTE_KW)
        specifies_dose = any(k in combined for k in DOSE_KW)

        rows.append({
            "nct_id": ident.get("nctId"),
            "indication": indication_label,
            "brief_title": ident.get("briefTitle"),
            "overall_status": ps.get("statusModule", {}).get("overallStatus"),
            "allocation": alloc,
            "masking": masking,
            "is_double_to_quadruple_blinded": is_blinded,
            "has_saline_or_sham_comparator": has_sham,
            "specifies_leukocyte_composition": specifies_leukocyte,
            "specifies_platelet_dose_or_paw_depa": specifies_dose,
            "meets_gold_standard_protocol": (is_blinded and has_sham and specifies_leukocyte and specifies_dose),
        })
    return rows


def main() -> int:
    print("HLTH-20469 Live Crossref & ClinicalTrials.gov v2 Musculoskeletal PRP Audit")
    print("=" * 90)

    lit = {k: fetch_crossref(d) for k, d in DOIS}
    for k, v in lit.items():
        print(f"Crossref {v['doi']:26s} ({v['year']}, cites={v['citation_count_crossref']:3d}): {v['title'][:52]}")

    print("-" * 90)
    by_nct = {}
    for label, intr, cond in QUERIES:
        for row in fetch_prp_trials(label, intr, cond, page_size=20):
            if row["nct_id"] and row["nct_id"] not in by_nct:
                by_nct[row["nct_id"]] = row
    trials = list(by_nct.values())
    n = len(trials)

    n_blinded = sum(1 for t in trials if t["is_double_to_quadruple_blinded"])
    n_open = sum(1 for t in trials if t["masking"] == "NONE")
    n_sham = sum(1 for t in trials if t["has_saline_or_sham_comparator"])
    n_leuk = sum(1 for t in trials if t["specifies_leukocyte_composition"])
    n_dose = sum(1 for t in trials if t["specifies_platelet_dose_or_paw_depa"])
    n_gold = sum(1 for t in trials if t["meets_gold_standard_protocol"])

    pct = lambda k: round(100.0 * k / n, 1) if n else 0.0
    print(f"Deduplicated interventional musculoskeletal PRP trials audited: {n}")
    print(f"  Double-to-quadruple blinded : {n_blinded:2d}/{n} ({pct(n_blinded)}%) | Open-label (NONE): {n_open}/{n} ({pct(n_open)}%)")
    print(f"  Saline/sham/placebo control : {n_sham:2d}/{n} ({pct(n_sham)}%)")
    print(f"  Specifies leukocyte (LP/LR) : {n_leuk:2d}/{n} ({pct(n_leuk)}%)")
    print(f"  Specifies platelet dose/PAW : {n_dose:2d}/{n} ({pct(n_dose)}%)")
    print(f"  Meets ALL 4 rigor criteria  : {n_gold:2d}/{n} ({pct(n_gold)}%)")

    summary = {
        "trials_audited": n,
        "double_to_quadruple_blinded_count": n_blinded,
        "double_to_quadruple_blinded_pct": pct(n_blinded),
        "open_label_count": n_open,
        "open_label_pct": pct(n_open),
        "saline_or_sham_controlled_count": n_sham,
        "saline_or_sham_controlled_pct": pct(n_sham),
        "specifies_leukocyte_composition_count": n_leuk,
        "specifies_leukocyte_composition_pct": pct(n_leuk),
        "specifies_platelet_dose_or_paw_depa_count": n_dose,
        "specifies_platelet_dose_or_paw_depa_pct": pct(n_dose),
        "meets_all_4_gold_standard_criteria_count": n_gold,
        "meets_all_4_gold_standard_criteria_pct": pct(n_gold),
    }

    report = {
        "problem_id": "HLTH-20469",
        "audit_utc_timestamp": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "summary": summary,
        "crossref_literature_baseline": lit,
        "clinicaltrials_v2_prp_trials": trials,
    }

    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-audit-hlth20469-results.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print("-" * 90)
    print(f"Wrote {out_path}")
    return 0 if (len(lit) == len(DOIS) and n >= 20) else 1


if __name__ == "__main__":
    raise SystemExit(main())
