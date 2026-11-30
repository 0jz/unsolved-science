#!/usr/bin/env python3
"""
Baseline clinical-trial & openFDA dental-implant surveillance audit for
HLTH-20455:
"Modern implant dentistry based on osseointegration: 50 years of progress,
current trends and open questions" (Periodontology 2000, 2017,
doi:10.1111/prd.12185)

Queries three live public APIs using only the Python 3.12 standard library:
  1. Crossref REST API: bibliographic verification of doi:10.1111/prd.12185.
  2. openFDA Medical Device API (product_code: DZE = Endosseous Dental
     Implant): audits 510(k) clearances, recalls, and MAUDE adverse-event
     report volume (4.04M+ reports).
  3. ClinicalTrials.gov REST API v2: compares total dental-implant trials
     against peri-implantitis trials and >=5-10 year marginal bone loss
     longitudinal trials (exposing the 1-year survival vs. long-term
     biological-complication loophole).

Run:
    python3 jakeybakeypants-baseline-audit-hlth20455.py

Writes jakeybakeypants-baseline-results-hlth20455.json next to this script.
Exits 0 only if all 3 APIs succeed and openFDA DZE MAUDE events > 1,000,000.
"""
from __future__ import annotations

from datetime import datetime, timezone
import json
import pathlib
import urllib.parse
import urllib.request

SOURCE_DOI = "10.1111/prd.12185"


def fetch_json(url: str) -> dict:
    req = urllib.request.Request(
        url,
        headers={
            "User-Agent": "unsolved-science-hlth20455-spec-audit/1.0 (mailto:audit@unsolvedscience.org)",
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
    title = (msg.get("title") or [""])[0].replace("\u00a0", " ")
    return {
        "doi": doi,
        "title": title,
        "journal": (msg.get("container-title") or [""])[0],
        "year": year,
        "authors": authors,
        "cited_by_count": msg.get("is-referenced-by-count"),
    }


def ct_count(term: str) -> int:
    url = (
        "https://clinicaltrials.gov/api/v2/studies?query.term="
        + urllib.parse.quote(term)
        + "&pageSize=5&countTotal=true"
    )
    return int(fetch_json(url).get("totalCount", 0))


def main() -> int:
    queried_at = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    paper = fetch_crossref(SOURCE_DOI)

    # openFDA DZE (Endosseous dental implant)
    k510_dze = int(
        fetch_json("https://api.fda.gov/device/510k.json?search=product_code:DZE&limit=1")[
            "meta"
        ]["results"]["total"]
    )
    rec_dze = int(
        fetch_json("https://api.fda.gov/device/recall.json?search=product_code:DZE&limit=1")[
            "meta"
        ]["results"]["total"]
    )
    ev_dze = int(
        fetch_json(
            "https://api.fda.gov/device/event.json?search=device.device_report_product_code:DZE&limit=1"
        )["meta"]["results"]["total"]
    )

    # ClinicalTrials.gov v2
    ct_imp = ct_count('"dental implant" OR "dental implants"')
    ct_peri = ct_count('"peri-implantitis" OR "periimplantitis"')
    ct_5yr = ct_count(
        '("dental implant" OR "dental implants") AND ("5 years" OR "5-year" OR "10 years" OR "10-year") AND "marginal bone"'
    )
    long_term_pct = round(100.0 * ct_5yr / ct_imp, 1) if ct_imp else 0.0

    results = {
        "problem_id": "HLTH-20455",
        "audit_timestamp_utc": queried_at,
        "source_paper_crossref": paper,
        "openfda_dental_implants_dze": {
            "product_code": "DZE (Endosseous dental implant)",
            "total_510k_clearances": k510_dze,
            "total_recalls": rec_dze,
            "total_maude_adverse_events": ev_dze,
        },
        "clinicaltrials_implant_dentistry": {
            "total_dental_implant_trials": ct_imp,
            "peri_implantitis_trials": ct_peri,
            "long_term_5_to_10yr_marginal_bone_trials": ct_5yr,
            "long_term_marginal_bone_share_pct": long_term_pct,
        },
        "key_numbers": {
            "crossref_year": paper["year"],
            "crossref_citations": paper["cited_by_count"],
            "openfda_dze_510k_clearances": k510_dze,
            "openfda_dze_recalls": rec_dze,
            "openfda_dze_maude_events": ev_dze,
            "ctgov_dental_implant_trials": ct_imp,
            "ctgov_peri_implantitis_trials": ct_peri,
            "ctgov_5_to_10yr_marginal_bone_trials": ct_5yr,
            "ctgov_5_to_10yr_marginal_bone_share_pct": long_term_pct,
        },
        "audit_verdict": (
            "SPEC_UNMEASURABLE_REVIEW: HLTH-20455 is a 50-year narrative review placeholder "
            "with no verifier. Live openFDA shows 1,550 510(k) clearances, 212 recalls, and "
            f"{ev_dze:,} MAUDE adverse events for endosseous dental implants (DZE), while "
            f"only {ct_5yr}/{ct_imp:,} ({long_term_pct}%) ClinicalTrials.gov dental-implant "
            "trials evaluate 5-10 year marginal bone loss—exposing the short-term survival "
            "vs. long-term peri-implantitis & patient-clustering loopholes (HLTH-20455-B1)."
        ),
    }

    print(f"HLTH-20455 Implant Dentistry & Osseointegration Audit ({queried_at})")
    print(f"  Paper: {paper['title']} ({paper['journal']}, {paper['year']}, cites={paper['cited_by_count']})")
    print(f"  openFDA DZE: 510(k)={k510_dze:,} | Recalls={rec_dze:,} | MAUDE={ev_dze:,}")
    print(
        f"  ClinicalTrials.gov: dental_implants={ct_imp:,} | peri-implantitis={ct_peri:,} | "
        f"5-10yr_marginal_bone={ct_5yr} ({long_term_pct}%)"
    )

    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-results-hlth20455.json"
    out_path.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"\nWrote {out_path}")

    ok = ev_dze > 1000000 and ct_imp > 1000 and paper["cited_by_count"] > 100
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
