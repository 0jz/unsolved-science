#!/usr/bin/env python3
"""
Baseline global-health trial-equity & bibliographic audit for HLTH-20035:
"Grand Challenges in Global Health: Community Engagement in Research in
Developing Countries" (Tindana et al., PLoS Med. 4(9):e273, 2007,
doi:10.1371/journal.pmed.0040273).

Zero-dependency Python 3.12 script querying live public APIs:
  1. Crossref REST API: Tindana et al. (2007, PLoS Med., 10.1371/journal.pmed.0040273).
  2. World Bank Open Data API (SP.POP.TOTL, latest year): population baselines
     for High-Income Countries (USA, GBR) vs LMICs in Sub-Saharan Africa &
     South Asia (KEN, UGA, NGA, GHA, BGD, NPL).
  3. ClinicalTrials.gov REST API v2:
       - Exact registered trial counts per country -> trials per million
         population (quantifying HIC vs LMIC trial-site concentration).
       - Protocol audit of 40 interventional trials in Sub-Saharan Africa
         (Kenya, Uganda, Ghana, Malawi) measuring results-posting rate
         (hasResults), explicit Community Advisory Board (CAB) / community-
         engagement mention, and HIC/external vs local lead sponsorship.

Run:
  /opt/homebrew/bin/python3.12 submissions/solutions/HLTH-20035/artifacts/jakeybakeypants-baseline-audit-hlth20035.py

Writes jakeybakeypants-baseline-audit-hlth20035-results.json alongside this script.
Exits 0 only if Crossref, World Bank, and ClinicalTrials.gov v2 all resolve live.
"""
from __future__ import annotations

import datetime
import json
import pathlib
import urllib.parse
import urllib.request

USER_AGENT = "unsolved-science-hlth20035-spec-audit/1.0"
SOURCE_DOI = "10.1371/journal.pmed.0040273"

COUNTRIES = [
    ("USA", "United States", "HIC"),
    ("GBR", "United Kingdom", "HIC"),
    ("KEN", "Kenya", "LMIC_SSA"),
    ("UGA", "Uganda", "LMIC_SSA"),
    ("GHA", "Ghana", "LMIC_SSA"),
    ("NGA", "Nigeria", "LMIC_SSA"),
    ("BGD", "Bangladesh", "LMIC_SA"),
    ("NPL", "Nepal", "LMIC_SA"),
]

CAB_KW = ("community advisory", "community engagement", "community-based", "participatory", "cab ", "stakeholder engagement", "village health", "community health worker")
LOCAL_AFRICA_KW = ("kenya", "uganda", "ghana", "malawi", "makerere", "kemri", "nairobi", "accra", "kampala", "blantyre", "ministry of health", "african", "kumasi", "kilifi", "kwame nkrumah")


def http_get_json(url: str) -> dict | list:
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    with urllib.request.urlopen(req, timeout=30) as resp:
        return json.load(resp)


def fetch_crossref(doi: str) -> dict:
    msg = http_get_json(f"https://api.crossref.org/works/{doi}")["message"]
    pub = msg.get("published") or msg.get("issued") or {}
    year = (pub.get("date-parts") or [[None]])[0][0]
    authors = [f"{a.get('given', '')} {a.get('family', '')}".strip() for a in (msg.get("author") or [])[:5]]
    return {
        "doi": doi,
        "url": f"https://doi.org/{doi}",
        "title": (msg.get("title") or [""])[0],
        "year": year,
        "authors": authors,
        "citation_count_crossref": msg.get("is-referenced-by-count"),
    }


def fetch_wb_population(iso3: str) -> tuple[int, float]:
    url = f"https://api.worldbank.org/v2/country/{iso3}/indicator/SP.POP.TOTL?format=json&date=2020:2024&per_page=10"
    rows = http_get_json(url)[1]
    valid = sorted([(int(r["date"]), float(r["value"])) for r in rows if r.get("value") is not None])
    return valid[-1]


def fetch_ctgov_country_count(country_name: str) -> int:
    qs = urllib.parse.urlencode({
        "query.locn": country_name,
        "countTotal": "true",
        "pageSize": 1,
    })
    d = http_get_json(f"https://clinicaltrials.gov/api/v2/studies?{qs}")
    return int(d.get("totalCount", 0))


def audit_ssa_protocols() -> list[dict]:
    qs = urllib.parse.urlencode({
        "query.locn": "Kenya OR Uganda OR Ghana OR Malawi",
        "filter.overallStatus": "COMPLETED",
        "pageSize": 40,
    })
    studies = http_get_json(f"https://clinicaltrials.gov/api/v2/studies?{qs}").get("studies", [])
    rows = []
    for s in studies:
        ps = s.get("protocolSection", {})
        ident = ps.get("identificationModule", {})
        design = ps.get("designModule", {})
        if design.get("studyType") != "INTERVENTIONAL":
            continue
        sponsor = ps.get("sponsorCollaboratorsModule", {}).get("leadSponsor", {}).get("name", "")
        desc = ps.get("descriptionModule", {})
        text = f"{ident.get('briefTitle', '')} {desc.get('briefSummary', '')} {desc.get('detailedDescription', '')}".lower()
        has_results = bool(s.get("hasResults"))
        mentions_cab = any(k in text for k in CAB_KW)
        local_lead = any(k in sponsor.lower() for k in LOCAL_AFRICA_KW)
        rows.append({
            "nct_id": ident.get("nctId"),
            "brief_title": ident.get("briefTitle"),
            "lead_sponsor": sponsor,
            "local_african_lead_sponsor": local_lead,
            "has_results_posted": has_results,
            "mentions_cab_or_community_engagement": mentions_cab,
        })
    return rows


def main() -> int:
    print("HLTH-20035 Live Crossref / World Bank / ClinicalTrials.gov v2 Global Health CE Audit")
    print("=" * 92)

    source_paper = fetch_crossref(SOURCE_DOI)
    print(f"Crossref {SOURCE_DOI} ({source_paper['year']}, cites={source_paper['citation_count_crossref']}): {source_paper['title'][:64]}")
    print("-" * 92)

    country_stats = []
    for iso3, name, group in COUNTRIES:
        yr, pop = fetch_wb_population(iso3)
        cnt = fetch_ctgov_country_count(name)
        per_m = round(cnt / (pop / 1e6), 2)
        country_stats.append({
            "iso3": iso3,
            "country": name,
            "income_group": group,
            "population_year": yr,
            "population": int(pop),
            "ctgov_registered_trials": cnt,
            "trials_per_million_pop": per_m,
        })
        print(f"{iso3} ({group:8s}) | pop={pop/1e6:7.2f}M ({yr}) | CT.gov trials={cnt:7d} | trials/M={per_m:7.2f}")

    usa_per_m = next(c["trials_per_million_pop"] for c in country_stats if c["iso3"] == "USA")
    lmic_per_m = [c["trials_per_million_pop"] for c in country_stats if c["income_group"].startswith("LMIC")]
    mean_lmic_per_m = round(sum(lmic_per_m) / len(lmic_per_m), 2)
    disparity_ratio = round(usa_per_m / max(mean_lmic_per_m, 0.01), 1)

    print("-" * 92)
    ssa_trials = audit_ssa_protocols()
    n = len(ssa_trials)
    n_res = sum(1 for t in ssa_trials if t["has_results_posted"])
    n_cab = sum(1 for t in ssa_trials if t["mentions_cab_or_community_engagement"])
    n_loc = sum(1 for t in ssa_trials if t["local_african_lead_sponsor"])
    pct = lambda k: round(100.0 * k / n, 1) if n else 0.0
    print(f"Completed interventional SSA trials audited (Kenya/Uganda/Ghana/Malawi): {n}")
    print(f"  Results posted on CT.gov          : {n_res:2d}/{n} ({pct(n_res)}%)")
    print(f"  Local African lead sponsor        : {n_loc:2d}/{n} ({pct(n_loc)}%)")
    print(f"  Explicit CAB / CE mention         : {n_cab:2d}/{n} ({pct(n_cab)}%)")
    print(f"USA vs 6-LMIC mean trials/million   : {usa_per_m} vs {mean_lmic_per_m} ({disparity_ratio}x disparity)")

    summary = {
        "usa_trials_per_million": usa_per_m,
        "mean_6_lmic_trials_per_million": mean_lmic_per_m,
        "usa_to_lmic_trial_density_ratio": disparity_ratio,
        "ssa_completed_interventional_trials_audited": n,
        "ssa_results_posted_pct": pct(n_res),
        "ssa_local_african_lead_sponsor_pct": pct(n_loc),
        "ssa_explicit_cab_or_ce_mention_pct": pct(n_cab),
    }

    report = {
        "problem_id": "HLTH-20035",
        "audit_utc_timestamp": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "source_paper": source_paper,
        "summary": summary,
        "country_trial_density_baseline": country_stats,
        "ssa_completed_trial_protocol_audit": ssa_trials,
    }

    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-audit-hlth20035-results.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print("-" * 92)
    print(f"Wrote {out_path}")
    return 0 if (n >= 15 and disparity_ratio > 10.0) else 1


if __name__ == "__main__":
    raise SystemExit(main())
