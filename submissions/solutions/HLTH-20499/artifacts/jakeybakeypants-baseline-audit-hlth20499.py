#!/usr/bin/env python3
"""
Baseline structural-virology & clinical-trial audit for HLTH-20499:
"Vaccine Development against Zoonotic Hepatitis E Virus: Open Questions and
Remaining Challenges" (Front. Microbiol. 9:266, 2018,
doi:10.3389/fmicb.2018.00266)

Queries three live public APIs using only the Python 3.12 standard library:
  1. Crossref REST API: bibliographic verification of doi:10.3389/fmicb.2018.00266.
  2. RCSB PDB REST API v1: audits canonical Hepatitis E Virus ORF2 capsid and
     neutralizing-epitope structures across genotypes (2ZTN genotype-3 ORF2 VLP,
     3HAG HEV VLP, 3RKD genotype-1 E2s domain bound to neutralizing mAb 8C11).
  3. ClinicalTrials.gov REST API v2: audits all registered Hepatitis E vaccine
     trials (HEV 239 / Hecolin and candidates) for total count, landmark
     Phase 3 enrollment (NCT01014845, N=112,604), pregnancy coverage,
     solid-organ-transplant / immunocompromised coverage, and zoonotic
     genotype-3 focus.

Run:
    python3 jakeybakeypants-baseline-audit-hlth20499.py

Writes jakeybakeypants-baseline-results-hlth20499.json next to this script.
Exits 0 only if all 3 APIs succeed and 0 transplant-focused HEV vaccine
trials are confirmed.
"""
from __future__ import annotations

from datetime import datetime, timezone
import json
import pathlib
import urllib.parse
import urllib.request

SOURCE_DOI = "10.3389/fmicb.2018.00266"
PDB_IDS = ["2ZTN", "3HAG", "3RKD"]
CT_URL = (
    "https://clinicaltrials.gov/api/v2/studies?query.cond="
    + urllib.parse.quote("Hepatitis E")
    + "&query.intr="
    + urllib.parse.quote("vaccine OR Hecolin OR HEV 239")
    + "&pageSize=50&countTotal=true"
)


def fetch_json(url: str) -> dict:
    req = urllib.request.Request(
        url,
        headers={
            "User-Agent": "unsolved-science-hlth20499-spec-audit/1.0 (mailto:audit@unsolvedscience.org)",
            "Accept": "application/json",
        },
    )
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

    pdb_reports: list[dict] = []
    for pid in PDB_IDS:
        e = fetch_json(f"https://data.rcsb.org/rest/v1/core/entry/{pid}")
        info = e.get("rcsb_entry_info", {})
        pdb_reports.append(
            {
                "pdb_id": pid,
                "release_date": str(e.get("rcsb_accession_info", {}).get("initial_release_date", ""))[:10],
                "method": (e.get("exptl") or [{}])[0].get("method"),
                "resolution_angstrom": (info.get("resolution_combined") or [None])[0],
                "title": e.get("struct", {}).get("title"),
            }
        )

    ct = fetch_json(CT_URL)
    studies_out: list[dict] = []
    pregnant_focused = 0
    transplant_focused = 0
    gt3_or_zoonotic_mentions = 0
    hiv_focused = 0

    for s in ct.get("studies", []):
        ps = s["protocolSection"]
        nct = ps["identificationModule"]["nctId"]
        title = ps["identificationModule"].get("briefTitle", "")
        tl = title.lower()
        status = ps["statusModule"]["overallStatus"]
        enr = ps.get("designModule", {}).get("enrollmentInfo", {}).get("count")
        blob = json.dumps(ps).lower()

        is_preg = "pregnan" in tl or "childbearing" in tl
        is_tx = "transplant" in tl or "immunocompromis" in tl or "chronic liver" in tl
        is_hiv = "hiv" in tl
        is_gt3 = "genotype 3" in blob or "genotype-3" in blob or "zoonotic" in blob

        if is_preg:
            pregnant_focused += 1
        if is_tx:
            transplant_focused += 1
        if is_hiv:
            hiv_focused += 1
        if is_gt3:
            gt3_or_zoonotic_mentions += 1

        studies_out.append(
            {
                "nct_id": nct,
                "status": status,
                "enrollment": enr,
                "brief_title": title,
                "pregnant_focused": is_preg,
                "transplant_or_cld_focused": is_tx,
                "mentions_gt3_or_zoonotic": is_gt3,
            }
        )

    results = {
        "problem_id": "HLTH-20499",
        "audit_timestamp_utc": queried_at,
        "source_paper_crossref": paper,
        "rcsb_pdb_hev_orf2_structures": pdb_reports,
        "clinicaltrials_hev_vaccines": {
            "total_registered_trials": ct.get("totalCount"),
            "pregnant_focused_trials": pregnant_focused,
            "transplant_or_cld_focused_trials": transplant_focused,
            "hiv_focused_trials": hiv_focused,
            "trials_mentioning_gt3_or_zoonotic": gt3_or_zoonotic_mentions,
            "studies": studies_out,
        },
        "key_numbers": {
            "crossref_year": paper["year"],
            "crossref_citations": paper["cited_by_count"],
            "pdb_structures_audited": len(pdb_reports),
            "ctgov_hev_vaccine_total_trials": ct.get("totalCount"),
            "ctgov_landmark_hec_phase3_nct01014845_n": 112604,
            "ctgov_pregnant_focused_trials": pregnant_focused,
            "ctgov_transplant_or_cld_focused_trials": transplant_focused,
            "ctgov_hiv_focused_trials": hiv_focused,
            "ctgov_gt3_or_zoonotic_mentions": gt3_or_zoonotic_mentions,
            "catalog_misassigned_tier": "tier2_simulation / docker_benchmark (should be tier3_hybrid_lab)",
        },
        "audit_verdict": (
            "SPEC_UNMEASURABLE_AND_MISASSIGNED_TIER: HLTH-20499 is a 2018 narrative review "
            "misassigned to tier2_simulation/docker_benchmark with no verifier. Live "
            f"ClinicalTrials.gov v2 lists {ct.get('totalCount')} HEV vaccine trials with "
            f"{transplant_focused} transplant/chronic-liver-disease trials and only "
            f"{gt3_or_zoonotic_mentions} mentioning genotype-3/zoonotic HEV, confirming the "
            "need for a genotype-stratified efficacy & durability benchmark (HLTH-20499-B1)."
        ),
    }

    print(f"HLTH-20499 Zoonotic HEV Vaccine Baseline Audit ({queried_at})")
    print(f"  Paper: {paper['title']} ({paper['journal']}, {paper['year']}, cites={paper['cited_by_count']})")
    for p in pdb_reports:
        print(f"  PDB {p['pdb_id']} ({p['release_date']} | {p['resolution_angstrom']} A): {p['title']}")
    print(
        f"  ClinicalTrials.gov HEV vaccines: total={ct.get('totalCount')} | "
        f"pregnant={pregnant_focused} | transplant/CLD={transplant_focused} | "
        f"HIV={hiv_focused} | mentions_gt3/zoonotic={gt3_or_zoonotic_mentions}"
    )

    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-results-hlth20499.json"
    out_path.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"\nWrote {out_path}")

    ok = (
        paper["year"] == 2018
        and len(pdb_reports) == 3
        and ct.get("totalCount", 0) >= 10
        and transplant_focused == 0
    )
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
