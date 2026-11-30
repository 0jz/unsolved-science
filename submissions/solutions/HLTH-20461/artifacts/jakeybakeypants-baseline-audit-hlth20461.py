#!/usr/bin/env python3
"""
Baseline radio-immunotherapy & clinical-trial audit for HLTH-20461
("Radiotherapy and immunotherapy: open questions and future strategies",
Trends in Cancer 8(1):53-68, 2022 [online 2021],
doi:10.1016/j.trecan.2021.10.003).

Closely overlapping catalog entry:
  HLTH-20561 ("Is an immune-oriented use of radiation therapy possible? An
  increasingly open question under the spotlight of immunotherapy",
  Oncologie 2024, doi:10.1515/oncologie-2024-0040, same OpenAlex topic T10158).

Why this baseline audit is needed:
  The catalog entry is tagged `tier2_simulation / docker_benchmark` with no
  implemented verifier (`verifiers/pending/hlth-20461` does not exist) and
  names zero falsifiable hypothesis, tumor type, radiation dose/fractionation
  schedule (e.g., 3x8 Gy vs. high-dose TREX1-inducing single fractions),
  sequencing window relative to immune checkpoint blockade, unirradiated
  out-of-field ("abscopal") lesion response rule, or randomized OS/PFS
  endpoint. Under this wording, single-arm RT+ICI trials confounded by
  in-field irradiated tumor shrinkage or ICI monotherapy response—or mouse
  syngeneic flank-tumor abscopal anecdotes—could falsely claim a "solution".

This zero-dependency (Python 3.12 stdlib only) script queries four live
public APIs:
  1. Crossref REST API for HLTH-20461 (doi:10.1016/j.trecan.2021.10.003) and
     overlapping HLTH-20561 (doi:10.1515/oncologie-2024-0040).
  2. Ensembl REST API (GRCh38) for 6 canonical radio-immunotherapy and
     cGAS-STING axis genes: PDCD1, CD274, CTLA4, CGAS, STING1, TREX1.
  3. Open Targets Platform v4 GraphQL: gnomAD LoF constraint (LOEUF),
     NSCLC (EFO_0003060) association score, and total associated diseases.
  4. ClinicalTrials.gov v2 REST API: total vs. Phase III trial counts for
     abscopal + ICI and SBRT + ICI combinations, quantifying the Phase I/II
     to Phase III translation gap.

Run:
  python3 jakeybakeypants-baseline-audit-hlth20461.py

Writes jakeybakeypants-baseline-results-hlth20461.json next to this script.
Exits 0 only if all 4 API sources succeed.
"""
from __future__ import annotations

import datetime
import json
import pathlib
import urllib.parse
import urllib.request

SOURCE_DOI = "10.1016/j.trecan.2021.10.003"
OVERLAP_DOI = "10.1515/oncologie-2024-0040"
NSCLC_EFO = "MONDO_0005233"

GENES = [
    ("PDCD1", "Immune checkpoint", "PD-1 inhibitory receptor on exhausted T cells"),
    ("CD274", "Immune checkpoint", "PD-L1 ligand upregulated by RT-induced IFN-gamma"),
    ("CTLA4", "Immune checkpoint", "T-cell priming checkpoint targeted with hypofractionated RT"),
    ("CGAS", "cGAS-STING axis", "Cytosolic dsDNA sensor activated by RT-induced micronuclei"),
    ("STING1", "cGAS-STING axis", "Type-I IFN adaptor driving dendritic-cell cross-priming"),
    ("TREX1", "cGAS-STING brake", "Cytosolic DNA exonuclease induced by >12-18 Gy RT, blocking abscopal response"),
]

HEADERS = {
    "User-Agent": "unsolved-science-hlth20461-audit/1.0",
    "Accept": "application/json",
}

OT_QUERY = """
query($id: String!, $efoId: String!) {
  target(ensemblId: $id) {
    id
    approvedSymbol
    geneticConstraint {
      constraintType
      oe
      oeUpper
      score
    }
    all: associatedDiseases(page: {index: 0, size: 1}) {
      count
    }
    nsclc: associatedDiseases(BFilter: $efoId, page: {index: 0, size: 5}) {
      rows { score disease { id name } }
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
            for a in m.get("author", [])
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
        {"query": OT_QUERY, "variables": {"id": ensembl_id, "efoId": NSCLC_EFO}},
    )
    target = resp["data"]["target"]
    lof = next(
        (c for c in (target.get("geneticConstraint") or []) if c.get("constraintType") == "lof"),
        {},
    )
    nsclc_rows = (target.get("nsclc") or {}).get("rows", [])
    match = next((r for r in nsclc_rows if r["disease"]["id"] == NSCLC_EFO), None)
    return {
        "lof_oe_upper_loeuf": round(float(lof["oeUpper"]), 4) if lof.get("oeUpper") is not None else None,
        "nsclc_association_score": round(float(match["score"]), 4) if match else 0.0,
        "associated_diseases_total": int((target.get("all") or {}).get("count", 0)),
    }


def fetch_ctgov_count(params: dict) -> int:
    url = "https://clinicaltrials.gov/api/v2/studies?" + urllib.parse.urlencode(
        {**params, "countTotal": "true", "pageSize": 1}
    )
    return int(get_json(url).get("totalCount", 0))


def main() -> int:
    audit_utc = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    source_meta = fetch_crossref(SOURCE_DOI)
    overlap_meta = fetch_crossref(OVERLAP_DOI)

    gene_records: dict[str, dict] = {}
    print(f"{'GENE':<8} {'AXIS':<19} {'ENSEMBL':<16} {'NSCLC_SCORE':<12} {'DISEASES':<10} {'LOEUF'}")
    print("-" * 76)

    for symbol, axis, role in GENES:
        ens = fetch_ensembl(symbol)
        ot = fetch_opentargets(ens["ensembl_id"])
        gene_records[symbol] = {
            "axis": axis,
            "role": role,
            "ensembl": ens,
            "opentargets_v4": ot,
        }
        loeuf_str = f"{ot['lof_oe_upper_loeuf']:.3f}" if ot["lof_oe_upper_loeuf"] is not None else "NA"
        print(
            f"{symbol:<8} {axis:<19} {ens['ensembl_id']:<16} "
            f"{ot['nsclc_association_score']:<12.4f} {ot['associated_diseases_total']:<10d} {loeuf_str}"
        )

    abscopal_all = fetch_ctgov_count(
        {"query.term": "abscopal AND (pembrolizumab OR nivolumab OR ipilimumab OR durvalumab)"}
    )
    abscopal_p3 = fetch_ctgov_count(
        {
            "query.term": "abscopal AND (pembrolizumab OR nivolumab OR ipilimumab OR durvalumab)",
            "filter.advanced": "AREA[Phase]PHASE3",
        }
    )
    sbrt_ici_all = fetch_ctgov_count(
        {"query.term": "(SBRT OR stereotactic body radiotherapy) AND (pembrolizumab OR nivolumab OR durvalumab)"}
    )
    sbrt_ici_p3 = fetch_ctgov_count(
        {
            "query.term": "(SBRT OR stereotactic body radiotherapy) AND (pembrolizumab OR nivolumab OR durvalumab)",
            "filter.advanced": "AREA[Phase]PHASE3",
        }
    )

    abscopal_p3_pct = round(100.0 * abscopal_p3 / abscopal_all, 2) if abscopal_all > 0 else 0.0
    sbrt_p3_pct = round(100.0 * sbrt_ici_p3 / sbrt_ici_all, 2) if sbrt_ici_all > 0 else 0.0

    print("\nClinicalTrials.gov v2 RT+ICI translation audit:")
    print(f"  Abscopal + ICI: {abscopal_all} total trials -> {abscopal_p3} Phase III ({abscopal_p3_pct}%)")
    print(f"  SBRT + ICI:     {sbrt_ici_all} total trials -> {sbrt_ici_p3} Phase III ({sbrt_p3_pct}%)")

    key_numbers = {
        "n_rt_ici_genes_audited": len(gene_records),
        "abscopal_ici_total_trials": abscopal_all,
        "abscopal_ici_phase3_trials": abscopal_p3,
        "abscopal_ici_phase3_pct": abscopal_p3_pct,
        "sbrt_ici_total_trials": sbrt_ici_all,
        "sbrt_ici_phase3_trials": sbrt_ici_p3,
        "sbrt_ici_phase3_pct": sbrt_p3_pct,
        "pdcd1_nsclc_score": gene_records["PDCD1"]["opentargets_v4"]["nsclc_association_score"],
        "cd274_nsclc_score": gene_records["CD274"]["opentargets_v4"]["nsclc_association_score"],
        "sting1_nsclc_score": gene_records["STING1"]["opentargets_v4"]["nsclc_association_score"],
        "trex1_nsclc_score": gene_records["TREX1"]["opentargets_v4"]["nsclc_association_score"],
        "source_paper_year": source_meta["year"],
        "source_paper_crossref_citations": source_meta["cited_by_count_crossref"],
        "overlapping_entry_hlth20561_year": overlap_meta["year"],
        "benchmark_pass": (
            f"NOT MET (baseline audit only): ClinicalTrials.gov v2 records {abscopal_all} abscopal+ICI "
            f"trials but only {abscopal_p3} Phase III ({abscopal_p3_pct}%), and {sbrt_ici_all} SBRT+ICI "
            f"trials but only {sbrt_ici_p3} Phase III ({sbrt_p3_pct}%), reflecting widespread failure of "
            "single-arm and preclinical abscopal signals to translate. Meanwhile, HLTH-20461 is "
            "mis-tiered as tier2_simulation/docker_benchmark with no verifier and overlaps HLTH-20561 "
            "(2024). Without randomized ICI-alone control arms, RECIST evaluation strictly on "
            "unirradiated out-of-field lesions, dose/fractionation specification, and OS/PFS endpoints, "
            "HLTH-20461 remains unmeasurable as written."
        ),
    }

    results = {
        "problem_id": "HLTH-20461",
        "source_paper": source_meta,
        "overlapping_catalog_entry_hlth20561": overlap_meta,
        "audit_timestamp_utc": audit_utc,
        "data_sources": {
            "crossref": f"https://api.crossref.org/works/{SOURCE_DOI}",
            "ensembl": "https://rest.ensembl.org/lookup/symbol/homo_sapiens/<SYMBOL>?content-type=application/json",
            "opentargets_v4": "https://api.platform.opentargets.org/api/v4/graphql",
            "clinicaltrials_v2": "https://clinicaltrials.gov/api/v2/studies",
        },
        "key_numbers": key_numbers,
        "genes": gene_records,
        "clinical_trials_rt_ici": {
            "abscopal_plus_ici": {"total": abscopal_all, "phase3": abscopal_p3, "phase3_pct": abscopal_p3_pct},
            "sbrt_plus_ici": {"total": sbrt_ici_all, "phase3": sbrt_ici_p3, "phase3_pct": sbrt_p3_pct},
        },
    }

    out = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-results-hlth20461.json"
    out.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"\nWrote {out}")
    print(f"Summary: {key_numbers['benchmark_pass']}")
    ok = len(gene_records) == len(GENES) and abscopal_all > 0 and sbrt_ici_all > 0
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
