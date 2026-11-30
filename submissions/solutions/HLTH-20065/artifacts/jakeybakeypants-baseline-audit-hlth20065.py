#!/usr/bin/env python3
"""
Baseline regulatory-science & post-market device safety audit for HLTH-20065:
"Grand Challenge: Applying Regulatory Science and Big Data to Improve Medical
Device Innovation" (IEEE Trans. Biomed. Eng., 2013,
doi:10.1109/tbme.2013.2244600)

Queries three live public APIs using only the Python 3.12 standard library:
  1. Crossref REST API: bibliographic verification of
     doi:10.1109/tbme.2013.2244600.
  2. openFDA Medical Device API (api.fda.gov/device/*):
     - 510(k) clearance total (510k.json) vs. PMA approval total (pma.json)
     - Device recalls total & top root causes (recall.json)
     - Enforcement recall classes: Class I, Class II, Class III (enforcement.json)
     - Passive MAUDE adverse event report volume (event.json)
  3. ClinicalTrials.gov REST API v2: compares total medical-device post-market
     studies against studies linking Unique Device Identifiers (UDI).

Run:
    python3 jakeybakeypants-baseline-audit-hlth20065.py

Writes jakeybakeypants-baseline-results-hlth20065.json next to this script.
Exits 0 only if all 3 APIs succeed and openFDA Class I recalls > 1000.
"""
from __future__ import annotations

from datetime import datetime, timezone
import json
import pathlib
import urllib.parse
import urllib.request

SOURCE_DOI = "10.1109/tbme.2013.2244600"


def fetch_json(url: str) -> dict:
    req = urllib.request.Request(
        url,
        headers={
            "User-Agent": "unsolved-science-hlth20065-spec-audit/1.0 (mailto:audit@unsolvedscience.org)",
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

    # openFDA Medical Device API
    k510_tot = int(fetch_json("https://api.fda.gov/device/510k.json?limit=1")["meta"]["results"]["total"])
    pma_tot = int(fetch_json("https://api.fda.gov/device/pma.json?limit=1")["meta"]["results"]["total"])
    rec_tot = int(fetch_json("https://api.fda.gov/device/recall.json?limit=1")["meta"]["results"]["total"])
    ev_tot = int(fetch_json("https://api.fda.gov/device/event.json?limit=1")["meta"]["results"]["total"])
    enf_classes = fetch_json(
        "https://api.fda.gov/device/enforcement.json?count=classification.exact"
    )["results"]
    rec_causes = fetch_json(
        "https://api.fda.gov/device/recall.json?count=root_cause_description.exact&limit=5"
    )["results"]

    cls_map = {r["term"]: int(r["count"]) for r in enf_classes}
    class_i = cls_map.get("Class I", 0)
    class_ii = cls_map.get("Class II", 0)
    class_iii = cls_map.get("Class III", 0)
    k510_to_pma = round(k510_tot / pma_tot, 2) if pma_tot else 0.0

    # ClinicalTrials.gov v2
    ct_postmarket = int(
        fetch_json(
            "https://clinicaltrials.gov/api/v2/studies?query.term="
            + urllib.parse.quote('"medical device" AND ("post-market" OR "postmarket")')
            + "&pageSize=5&countTotal=true"
        ).get("totalCount", 0)
    )
    ct_udi = int(
        fetch_json(
            "https://clinicaltrials.gov/api/v2/studies?query.term="
            + urllib.parse.quote('"Unique Device Identifier" OR ("medical device" AND UDI)')
            + "&pageSize=5&countTotal=true"
        ).get("totalCount", 0)
    )
    udi_pct = round(100.0 * ct_udi / ct_postmarket, 1) if ct_postmarket else 0.0

    results = {
        "problem_id": "HLTH-20065",
        "audit_timestamp_utc": queried_at,
        "source_paper_crossref": paper,
        "openfda_device_landscape": {
            "total_510k_clearances": k510_tot,
            "total_pma_approvals": pma_tot,
            "ratio_510k_to_pma": k510_to_pma,
            "total_device_recalls": rec_tot,
            "total_maude_adverse_events": ev_tot,
            "enforcement_classifications": cls_map,
            "top_recall_root_causes": rec_causes,
        },
        "clinicaltrials_device_surveillance": {
            "postmarket_device_studies": ct_postmarket,
            "udi_linked_device_studies": ct_udi,
            "udi_to_postmarket_ratio_pct": udi_pct,
        },
        "key_numbers": {
            "crossref_year": paper["year"],
            "crossref_citations": paper["cited_by_count"],
            "openfda_510k_total": k510_tot,
            "openfda_pma_total": pma_tot,
            "openfda_510k_to_pma_ratio": k510_to_pma,
            "openfda_recalls_total": rec_tot,
            "openfda_class_i_recalls": class_i,
            "openfda_class_ii_recalls": class_ii,
            "openfda_class_iii_recalls": class_iii,
            "openfda_maude_events_total": ev_tot,
            "ctgov_postmarket_device_studies": ct_postmarket,
            "ctgov_udi_device_studies": ct_udi,
            "ctgov_udi_share_pct": udi_pct,
            "catalog_misassigned_tier": "tier2_simulation / docker_benchmark (should be tier3_hybrid_lab)",
        },
        "audit_verdict": (
            "SPEC_UNMEASURABLE_EDITORIAL: HLTH-20065 is a 2013 IEEE TBME grand-challenge "
            "editorial misassigned to tier2_simulation/docker_benchmark with no verifier. "
            f"Live openFDA shows {k510_tot:,} 510(k) vs {pma_tot:,} PMA ({k510_to_pma}x), "
            f"{rec_tot:,} recalls ({class_i:,} Class I), and {ev_tot:,} passive denominator-free "
            f"MAUDE reports, while ClinicalTrials.gov lists {ct_postmarket:,} post-market device "
            f"studies vs only {ct_udi} ({udi_pct}%) UDI-linked studies—motivating HLTH-20065-B1."
        ),
    }

    print(f"HLTH-20065 Medical Device Regulatory Science Baseline Audit ({queried_at})")
    print(f"  Paper: {paper['title']} ({paper['journal']}, {paper['year']}, cites={paper['cited_by_count']})")
    print(f"  openFDA: 510(k)={k510_tot:,} | PMA={pma_tot:,} ({k510_to_pma}x) | Recalls={rec_tot:,} | MAUDE={ev_tot:,}")
    print(f"  Enforcement classes: Class I={class_i:,} | Class II={class_ii:,} | Class III={class_iii:,}")
    print(f"  Top recall root causes: {[(r['term'], r['count']) for r in rec_causes[:4]]}")
    print(f"  ClinicalTrials.gov: post-market device={ct_postmarket:,} | UDI-linked={ct_udi} ({udi_pct}%)")

    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-results-hlth20065.json"
    out_path.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"\nWrote {out_path}")

    ok = paper["year"] == 2013 and class_i > 1000 and ev_tot > 1000000
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
