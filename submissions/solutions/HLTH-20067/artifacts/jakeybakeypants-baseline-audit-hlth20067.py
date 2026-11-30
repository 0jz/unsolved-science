#!/usr/bin/env python3
"""
Baseline precancer-genomics & clinical-trial audit for HLTH-20067
("Defining precancer: a grand challenge for the cancer community",
Nat. Rev. Cancer 2024, doi:10.1038/s41568-024-00744-0).

Why this baseline audit is needed:
  The catalog statement ("Peer-reviewed open frontier (2024, 46 citations)
  in Medicine & Clinical Sciences > Oncology. Ready for anti-loophole
  formalization, benchmarking, or verifiable breakthroughs.") is a consensus
  perspective mis-tiered as `tier2_simulation / docker_benchmark` with no
  implemented verifier (`verifiers/pending/hlth-20067` does not exist) and
  zero falsifiable hypothesis, organ/precancer lesion (DCIS, Barrett's
  esophagus, MGUS, colorectal adenoma, PanIN), progression-to-invasive-
  cancer horizon, overdiagnosis/overtreatment ceiling, or randomized
  de-escalation endpoint. Under this wording, detecting somatic clonal
  driver mutations (e.g., NOTCH1/TP53 clones ubiquitous in normal aging
  esophagus/skin) or retrospective cross-sectional histology classifiers
  could falsely claim to "define precancer".

This zero-dependency (Python 3.12 stdlib only) script queries four live
public APIs:
  1. Crossref REST API (doi:10.1038/s41568-024-00744-0).
  2. Ensembl REST API (GRCh38) for 6 canonical precancer-to-invasive-cancer
     drivers: TP53, KRAS, APC, CDKN2A, PIK3CA, NOTCH1.
  3. Open Targets Platform v4 GraphQL: gnomAD LoF constraint (LOEUF) and
     total associated human diseases.
  4. ClinicalTrials.gov v2 REST API: interventional vs. active-surveillance/
     progression trial counts across three canonical human precancers
     (DCIS, Barrett's esophagus, MGUS).

Run:
  python3 jakeybakeypants-baseline-audit-hlth20067.py

Writes jakeybakeypants-baseline-results-hlth20067.json next to this script.
Exits 0 only if all 4 API sources succeed.
"""
from __future__ import annotations

import datetime
import json
import pathlib
import statistics
import urllib.parse
import urllib.request

SOURCE_DOI = "10.1038/s41568-024-00744-0"

DRIVERS = [
    ("TP53", "High-grade dysplasia / invasive progression (also prevalent in normal aging sun-exposed skin & esophagus)"),
    ("KRAS", "Early PanIN / colorectal serrated & lung AAH driver; frequent in non-progressing lesions"),
    ("APC", "Gatekeeper of colorectal adenoma initiation; most adenomas never progress to carcinoma"),
    ("CDKN2A", "Early Barrett's esophagus clonal loss; often present in non-progressing metaplasia"),
    ("PIK3CA", "Frequent in DCIS & benign proliferative breast lesions without guaranteed invasion"),
    ("NOTCH1", "Dominant somatic clone in histologically normal aging human esophagus (often tumor-suppressive/non-progressing)"),
]

HEADERS = {
    "User-Agent": "unsolved-science-hlth20067-audit/1.0",
    "Accept": "application/json",
}

OT_QUERY = """
query($id: String!) {
  target(ensemblId: $id) {
    id
    approvedSymbol
    geneticConstraint {
      constraintType
      oe
      oeUpper
      score
    }
    associatedDiseases(page: {index: 0, size: 1}) {
      count
    }
  }
}
"""


def get_json(url: str) -> dict:
    req = urllib.request.Request(url, headers=HEADERS)
    with urllib.request.urlopen(req, timeout=30) as resp:
        return json.loads(resp.read().decode("utf-8"))


def post_json(url: str, payload: dict) -> dict:
    req = urllib.request.Request(
        url,
        data=json.dumps(payload).encode("utf-8"),
        headers={**HEADERS, "Content-Type": "application/json"},
    )
    with urllib.request.urlopen(req, timeout=30) as resp:
        return json.loads(resp.read().decode("utf-8"))


def fetch_crossref(doi: str) -> dict:
    m = get_json(f"https://api.crossref.org/works/{doi}")["message"]
    return {
        "doi": doi,
        "title": (m.get("title") or [""])[0],
        "authors": [
            f"{a.get('given', '')} {a.get('family', '')}".strip()
            for a in m.get("author", [])[:6]
        ],
        "journal": (m.get("container-title") or [""])[0],
        "year": m.get("published", {}).get("date-parts", [[None]])[0][0],
        "cited_by_count_crossref": int(m.get("is-referenced-by-count", 0)),
    }


def fetch_ensembl(symbol: str) -> dict:
    url = f"https://rest.ensembl.org/lookup/symbol/homo_sapiens/{urllib.parse.quote(symbol)}?content-type=application/json"
    d = get_json(url)
    return {
        "ensembl_id": d["id"],
        "chromosome": str(d["seq_region_name"]),
        "start": int(d["start"]),
        "end": int(d["end"]),
        "canonical_transcript": str(d.get("canonical_transcript", "")),
    }


def fetch_opentargets(ensembl_id: str) -> dict:
    resp = post_json(
        "https://api.platform.opentargets.org/api/v4/graphql",
        {"query": OT_QUERY, "variables": {"id": ensembl_id}},
    )
    target = resp["data"]["target"]
    lof = next(
        (c for c in (target.get("geneticConstraint") or []) if c.get("constraintType") == "lof"),
        {},
    )
    return {
        "lof_oe_upper_loeuf": round(float(lof["oeUpper"]), 4) if lof.get("oeUpper") is not None else None,
        "associated_diseases_count": int((target.get("associatedDiseases") or {}).get("count", 0)),
    }


def fetch_ctgov_count(term: str) -> int:
    url = "https://clinicaltrials.gov/api/v2/studies?" + urllib.parse.urlencode(
        {"query.term": term, "filter.advanced": "AREA[StudyType]INTERVENTIONAL", "countTotal": "true", "pageSize": 1}
    )
    return int(get_json(url).get("totalCount", 0))


def main() -> int:
    audit_utc = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    source_meta = fetch_crossref(SOURCE_DOI)

    gene_records: dict[str, dict] = {}
    print(f"{'GENE':<8} {'ENSEMBL':<16} {'DISEASES':<10} {'LOEUF':<8} {'PRECANCER CONTEXT'}")
    print("-" * 82)

    for symbol, note in DRIVERS:
        ens = fetch_ensembl(symbol)
        ot = fetch_opentargets(ens["ensembl_id"])
        gene_records[symbol] = {
            "precancer_context": note,
            "ensembl": ens,
            "opentargets_v4": ot,
        }
        loeuf_str = f"{ot['lof_oe_upper_loeuf']:.3f}" if ot["lof_oe_upper_loeuf"] is not None else "NA"
        print(
            f"{symbol:<8} {ens['ensembl_id']:<16} {ot['associated_diseases_count']:<10d} "
            f"{loeuf_str:<8} {note[:38]}..."
        )

    dcis_all = fetch_ctgov_count('"ductal carcinoma in situ" OR DCIS')
    dcis_as = fetch_ctgov_count('("ductal carcinoma in situ" OR DCIS) AND "active surveillance"')
    barretts_all = fetch_ctgov_count('"Barrett esophagus" OR "Barrett\'s esophagus"')
    barretts_surv = fetch_ctgov_count('("Barrett esophagus" OR "Barrett\'s esophagus") AND (surveillance OR progression)')
    mgus_all = fetch_ctgov_count('"monoclonal gammopathy of undetermined significance" OR MGUS')
    mgus_surv = fetch_ctgov_count('("monoclonal gammopathy of undetermined significance" OR MGUS) AND (progression OR surveillance)')

    dcis_as_pct = round(100.0 * dcis_as / dcis_all, 2) if dcis_all > 0 else 0.0
    barretts_pct = round(100.0 * barretts_surv / barretts_all, 2) if barretts_all > 0 else 0.0
    mgus_pct = round(100.0 * mgus_surv / mgus_all, 2) if mgus_all > 0 else 0.0

    print("\nClinicalTrials.gov v2 Precancer Active-Surveillance / Progression Audit:")
    print(f"  DCIS:               {dcis_all:>4} interventional -> {dcis_as:>3} active surveillance ({dcis_as_pct}%)")
    print(f"  Barrett's esophagus:{barretts_all:>4} interventional -> {barretts_surv:>3} surveillance/progression ({barretts_pct}%)")
    print(f"  MGUS:               {mgus_all:>4} interventional -> {mgus_surv:>3} progression/surveillance ({mgus_pct}%)")

    loeufs = [
        r["opentargets_v4"]["lof_oe_upper_loeuf"]
        for r in gene_records.values()
        if r["opentargets_v4"]["lof_oe_upper_loeuf"] is not None
    ]

    key_numbers = {
        "n_precancer_drivers_audited": len(gene_records),
        "median_loeuf_across_drivers": round(statistics.median(loeufs), 4),
        "notch1_loeuf": gene_records["NOTCH1"]["opentargets_v4"]["lof_oe_upper_loeuf"],
        "notch1_associated_diseases": gene_records["NOTCH1"]["opentargets_v4"]["associated_diseases_count"],
        "tp53_associated_diseases": gene_records["TP53"]["opentargets_v4"]["associated_diseases_count"],
        "dcis_interventional_trials": dcis_all,
        "dcis_active_surveillance_trials": dcis_as,
        "dcis_active_surveillance_pct": dcis_as_pct,
        "barretts_interventional_trials": barretts_all,
        "barretts_surveillance_progression_trials": barretts_surv,
        "barretts_surveillance_pct": barretts_pct,
        "mgus_interventional_trials": mgus_all,
        "mgus_progression_surveillance_trials": mgus_surv,
        "mgus_progression_pct": mgus_pct,
        "source_paper_year": source_meta["year"],
        "source_paper_crossref_citations": source_meta["cited_by_count_crossref"],
        "benchmark_pass": (
            f"NOT MET (baseline audit only): Across 6 canonical precancer-to-invasive-cancer drivers "
            f"(median LOEUF={statistics.median(loeufs):.3f}; TP53={gene_records['TP53']['opentargets_v4']['associated_diseases_count']:,} "
            f"diseases; NOTCH1={gene_records['NOTCH1']['opentargets_v4']['associated_diseases_count']:,} diseases, "
            f"LOEUF={gene_records['NOTCH1']['opentargets_v4']['lof_oe_upper_loeuf']}), somatic mutations alone "
            "cannot separate lethal progressing precancers from benign aging clones. Meanwhile, "
            f"ClinicalTrials.gov v2 shows only {dcis_as}/{dcis_all} ({dcis_as_pct}%) interventional DCIS "
            f"trials test active surveillance ({barretts_surv}/{barretts_all}={barretts_pct}% in Barrett's; "
            f"{mgus_surv}/{mgus_all}={mgus_pct}% in MGUS). Without longitudinal invasive-progression "
            "discrimination and overtreatment-reduction endpoints, HLTH-20067 is unmeasurable as written."
        ),
    }

    results = {
        "problem_id": "HLTH-20067",
        "source_paper": source_meta,
        "audit_timestamp_utc": audit_utc,
        "data_sources": {
            "crossref": f"https://api.crossref.org/works/{SOURCE_DOI}",
            "ensembl": "https://rest.ensembl.org/lookup/symbol/homo_sapiens/<SYMBOL>?content-type=application/json",
            "opentargets_v4": "https://api.platform.opentargets.org/api/v4/graphql",
            "clinicaltrials_v2": "https://clinicaltrials.gov/api/v2/studies",
        },
        "key_numbers": key_numbers,
        "precancer_drivers": gene_records,
        "clinical_trials_precancer": {
            "dcis": {"total": dcis_all, "active_surveillance": dcis_as, "pct": dcis_as_pct},
            "barretts_esophagus": {"total": barretts_all, "surveillance_or_progression": barretts_surv, "pct": barretts_pct},
            "mgus": {"total": mgus_all, "progression_or_surveillance": mgus_surv, "pct": mgus_pct},
        },
    }

    out = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-results-hlth20067.json"
    out.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"\nWrote {out}")
    print(f"Summary: {key_numbers['benchmark_pass']}")
    ok = len(gene_records) == len(DRIVERS) and dcis_all > 0 and barretts_all > 0 and mgus_all > 0
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
