#!/usr/bin/env python3
"""
Baseline multi-database audit for LIFE-20152:
"Grand challenges: Actualizing the potential of the gut microbiome to address
global nutrition challenges" (Front. Microbiomes, 2023,
doi:10.3389/frmbi.2023.1146827).

Zero-dependency Python 3.12 script querying live public APIs:
  1. Crossref REST API: source paper (10.3389/frmbi.2023.1146827) and the
     landmark Bangladesh MDCF-2 RCT (Chen et al., NEJM 2021,
     10.1056/NEJMoa2023294).
  2. World Bank Open Data API (WLD, 2015-2024):
       - SH.STA.STNT.ME.ZS  child stunting under age 5 (% modeled estimate)
       - SN.ITK.DEFC.ZS     prevalence of undernourishment (% of population)
       - SH.STA.OWGH.ME.ZS  child overweight under age 5 (% double burden)
  3. ClinicalTrials.gov REST API v2: audits registered gut-microbiome
     malnutrition & MDCF trials, classifying primary outcomes into
     anthropometric growth endpoints (WLZ/LAZ/WAZ/MUAC/weight/height) vs
     microbiome-only surrogate endpoints (alpha diversity / composition).

Run:
  /opt/homebrew/bin/python3.12 submissions/solutions/LIFE-20152/artifacts/jakeybakeypants-baseline-audit-life20152.py

Writes jakeybakeypants-baseline-audit-life20152-results.json alongside this script.
Exits 0 only if Crossref, World Bank, and ClinicalTrials.gov v2 all resolve live.
"""
from __future__ import annotations

import datetime
import json
import pathlib
import urllib.parse
import urllib.request

USER_AGENT = "unsolved-science-life20152-spec-audit/1.0"

DOIS = [
    ("Source_Front_Microbiomes_2023", "10.3389/frmbi.2023.1146827"),
    ("Chen_2021_NEJM_MDCF2", "10.1056/NEJMoa2023294"),
]

WB_INDICATORS = {
    "child_stunting_under5_pct": "SH.STA.STNT.ME.ZS",
    "undernourishment_pct": "SN.ITK.DEFC.ZS",
    "child_overweight_under5_pct": "SH.STA.OWGH.ME.ZS",
}

ANTHRO_KEYWORDS = ("wlz", "laz", "waz", "whz", "haz", "muac", "weight", "height", "length", "stunt", "growth", "anthropometr", "z-score")
MICROBIOME_ONLY_KEYWORDS = ("microbiom", "microbiota", "diversity", "shannon", "16s", "metagenom", "taxa", "bacterial")


def http_get_json(url: str) -> dict | list:
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    with urllib.request.urlopen(req, timeout=30) as resp:
        return json.load(resp)


def fetch_crossref(doi: str) -> dict:
    msg = http_get_json(f"https://api.crossref.org/works/{doi}")["message"]
    pub = msg.get("published") or msg.get("issued") or {}
    year = (pub.get("date-parts") or [[None]])[0][0]
    authors = [
        f"{a.get('given', '')} {a.get('family', '')}".strip()
        for a in (msg.get("author") or [])[:5]
    ]
    return {
        "doi": doi,
        "url": f"https://doi.org/{doi}",
        "title": (msg.get("title") or [""])[0],
        "year": year,
        "authors": authors,
        "citation_count_crossref": msg.get("is-referenced-by-count"),
    }


def fetch_world_bank(code: str) -> dict:
    url = f"https://api.worldbank.org/v2/country/WLD/indicator/{code}?format=json&date=2015:2024&per_page=20"
    data = http_get_json(url)
    series = {int(r["date"]): round(float(r["value"]), 2) for r in data[1] if r.get("value") is not None}
    years = sorted(series)
    return {
        "indicator": code,
        "first_year": years[0],
        "first_value": series[years[0]],
        "latest_year": years[-1],
        "latest_value": series[years[-1]],
        "change": round(series[years[-1]] - series[years[0]], 2),
        "values": {str(y): series[y] for y in years},
    }


def fetch_ctgov_trials(query_term: str, page_size: int = 20) -> list[dict]:
    qs = urllib.parse.urlencode({"query.term": query_term, "pageSize": page_size})
    url = f"https://clinicaltrials.gov/api/v2/studies?{qs}"
    studies = http_get_json(url).get("studies", [])
    rows = []
    for s in studies:
        ps = s.get("protocolSection", {})
        ident = ps.get("identificationModule", {})
        status = ps.get("statusModule", {}).get("overallStatus")
        design = ps.get("designModule", {})
        enrollment = design.get("enrollmentInfo", {}).get("count")
        primaries = [
            o.get("measure", "")
            for o in ps.get("outcomesModule", {}).get("primaryOutcomes", [])
        ]
        joined = " ".join(primaries).lower()
        has_anthro = any(k in joined for k in ANTHRO_KEYWORDS)
        has_microbiome = any(k in joined for k in MICROBIOME_ONLY_KEYWORDS)
        rows.append({
            "nct_id": ident.get("nctId"),
            "brief_title": ident.get("briefTitle"),
            "overall_status": status,
            "enrollment": enrollment,
            "primary_outcomes": primaries[:3],
            "has_anthropometric_primary": has_anthro,
            "has_microbiome_primary": has_microbiome,
            "microbiome_surrogate_only_primary": (has_microbiome and not has_anthro),
        })
    return rows


def main() -> int:
    print("LIFE-20152 Live Crossref / World Bank / ClinicalTrials.gov v2 Nutrition-Microbiome Audit")
    print("=" * 90)

    lit = {k: fetch_crossref(d) for k, d in DOIS}
    for k, v in lit.items():
        print(f"Crossref {v['doi']} ({v['year']}, cites={v['citation_count_crossref']}): {v['title'][:64]}")

    print("-" * 90)
    wb = {}
    for k, code in WB_INDICATORS.items():
        wb[k] = fetch_world_bank(code)
        print(f"World Bank {code:18s}: {wb[k]['first_value']} ({wb[k]['first_year']}) -> {wb[k]['latest_value']} ({wb[k]['latest_year']}) [{wb[k]['change']:+.2f} pp]")

    print("-" * 90)
    mdcf_trials = fetch_ctgov_trials("microbiome directed complementary food", page_size=10)
    malnut_trials = fetch_ctgov_trials("gut microbiome malnutrition", page_size=25)
    # Deduplicate by NCT ID
    by_nct = {}
    for t in mdcf_trials + malnut_trials:
        if t["nct_id"]:
            by_nct[t["nct_id"]] = t
    all_trials = list(by_nct.values())

    n_anthro = sum(1 for t in all_trials if t["has_anthropometric_primary"])
    n_micro_only = sum(1 for t in all_trials if t["microbiome_surrogate_only_primary"])
    n_completed = sum(1 for t in all_trials if t["overall_status"] == "COMPLETED")

    print(
        f"ClinicalTrials.gov v2 deduplicated trials audited: {len(all_trials)} "
        f"(COMPLETED={n_completed}, anthropometric_primary={n_anthro}, microbiome_surrogate_only_primary={n_micro_only})"
    )
    for t in mdcf_trials:
        print(
            f"  MDCF trial {t['nct_id']} | status={str(t['overall_status']):10s} "
            f"| anthro_primary={str(t['has_anthropometric_primary']):5s} | {str(t['brief_title'])[:48]}"
        )

    summary = {
        "world_bank_stunting_under5_2015_to_2024_pct": [
            wb["child_stunting_under5_pct"]["first_value"],
            wb["child_stunting_under5_pct"]["latest_value"],
        ],
        "world_bank_stunting_change_pp": wb["child_stunting_under5_pct"]["change"],
        "world_bank_undernourishment_2015_to_2024_pct": [
            wb["undernourishment_pct"]["first_value"],
            wb["undernourishment_pct"]["latest_value"],
        ],
        "world_bank_child_overweight_2015_to_2024_pct": [
            wb["child_overweight_under5_pct"]["first_value"],
            wb["child_overweight_under5_pct"]["latest_value"],
        ],
        "ctgov_trials_audited": len(all_trials),
        "ctgov_mdcf_trials_found": len(mdcf_trials),
        "ctgov_completed_trials": n_completed,
        "ctgov_trials_with_anthropometric_primary": n_anthro,
        "ctgov_trials_with_microbiome_surrogate_only_primary": n_micro_only,
        "pct_trials_lacking_anthropometric_primary": round(
            100.0 * (len(all_trials) - n_anthro) / len(all_trials), 1
        ) if all_trials else 0.0,
    }

    report = {
        "problem_id": "LIFE-20152",
        "audit_utc_timestamp": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "summary": summary,
        "crossref_literature_baseline": lit,
        "world_bank_nutrition_baseline": wb,
        "clinicaltrials_v2_mdcf_trials": mdcf_trials,
        "clinicaltrials_v2_deduplicated_sample": all_trials,
    }

    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-audit-life20152-results.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print("-" * 90)
    print(f"Trials lacking anthropometric primary endpoint: {summary['pct_trials_lacking_anthropometric_primary']}%")
    print(f"Wrote {out_path}")
    return 0 if (len(lit) == len(DOIS) and len(all_trials) > 0) else 1


if __name__ == "__main__":
    raise SystemExit(main())
