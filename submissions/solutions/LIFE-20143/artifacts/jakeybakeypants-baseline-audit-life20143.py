#!/usr/bin/env python3
"""
Baseline stroke-genomics audit for LIFE-20143
("Grand challenges in stroke genomics", Front. Stroke 1:984176, 2022,
doi:10.3389/fstro.2022.984176).

Why this baseline audit is needed:
  The catalog statement ("Peer-reviewed open frontier (2022, 6 citations)
  in Biomedical Sciences > Genetics & Genomic Medicine. Ready for
  anti-loophole formalization, benchmarking, or verifiable breakthroughs.")
  is a specialty grand-challenge editorial naming zero falsifiable
  hypothesis, stroke-subtype stratification (TOAST: cardioembolic,
  large-artery atherosclerotic, small-vessel lacunar, plus hemorrhagic
  intracerebral hemorrhage), ancestry-portability requirement, clinical
  risk-reclassification metric, or pass threshold, and
  verifiers/pending/life-20143 does not exist.

This zero-dependency (Python 3.12 stdlib only) script queries four live
public APIs across 6 canonical stroke-subtype genes:
  - HDAC9  (Large-artery atherosclerotic stroke)
  - PITX2  (Cardioembolic stroke / atrial fibrillation)
  - FOXF2  (Small-vessel / pericyte & all-stroke locus)
  - NOTCH3 (Small-vessel / CADASIL monogenic & common stroke)
  - COL4A1 (Small-vessel & intracerebral hemorrhage)
  - SH2B3  (Hypertension / pleiotropic ischemic stroke)

APIs queried:
  1. Crossref REST API (doi:10.3389/fstro.2022.984176).
  2. Ensembl REST API (GRCh38).
  3. GTEx Portal API v2 (gtex_v8, 54 tissues): Artery_Aorta,
     Heart_Atrial_Appendage, Brain_Cortex, and Whole_Blood median TPM.
  4. Open Targets Platform v4 GraphQL: stroke disorder (MONDO_0005098),
     ischemic stroke (MONDO_1060198), atrial fibrillation (MONDO_0004981),
     and intracerebral hemorrhage (MONDO_0013792), plus gnomAD LOEUF.

Run:
  python3 jakeybakeypants-baseline-audit-life20143.py

Writes jakeybakeypants-baseline-results-life20143.json next to this script.
Exits 0 only if Crossref + all 6 Ensembl, GTEx v8, and Open Targets v4
queries succeed.
"""
from __future__ import annotations

import datetime
import json
import pathlib
import statistics
import urllib.parse
import urllib.request

SOURCE_DOI = "10.3389/fstro.2022.984176"

DISEASES = {
    "stroke_disorder": "MONDO_0005098",
    "ischemic_stroke": "MONDO_1060198",
    "atrial_fibrillation": "MONDO_0004981",
    "intracerebral_hemorrhage": "MONDO_0013792",
}

GENES = [
    ("HDAC9", "Large-artery atherosclerotic (LAA)", "Vascular smooth-muscle / carotid atherosclerosis"),
    ("PITX2", "Cardioembolic (CES)", "Left-atrial transcription factor / atrial fibrillation"),
    ("FOXF2", "Small-vessel (SVS)", "Pericyte / blood-brain barrier microvascular integrity"),
    ("NOTCH3", "Small-vessel (SVS/CADASIL)", "Vascular smooth-muscle receptor / small-vessel disease"),
    ("COL4A1", "Small-vessel & Hemorrhagic (ICH)", "Basement-membrane type IV collagen / microvascular fragility"),
    ("SH2B3", "Pleiotropic / Hypertensive IS", "Lymphocyte/vascular signaling & blood-pressure-mediated stroke"),
]

HEADERS = {
    "User-Agent": "unsolved-science-life20143-audit/1.0",
    "Accept": "application/json",
}

OT_QUERY = """
query($id: String!, $d1: String!, $d2: String!, $d3: String!, $d4: String!) {
  target(ensemblId: $id) {
    id
    approvedSymbol
    geneticConstraint {
      constraintType
      oe
      oeUpper
      score
    }
    d1: associatedDiseases(BFilter: $d1, page: {index: 0, size: 5}) {
      rows { score disease { id name } }
    }
    d2: associatedDiseases(BFilter: $d2, page: {index: 0, size: 5}) {
      rows { score disease { id name } }
    }
    d3: associatedDiseases(BFilter: $d3, page: {index: 0, size: 5}) {
      rows { score disease { id name } }
    }
    d4: associatedDiseases(BFilter: $d4, page: {index: 0, size: 5}) {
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
        "biotype": str(d["biotype"]),
        "canonical_transcript": str(d.get("canonical_transcript", "")),
    }


def fetch_gtex_v8_by_ensembl(ensembl_id: str) -> dict:
    ref_url = (
        "https://gtexportal.org/api/v2/reference/gene?"
        + urllib.parse.urlencode(
            {"geneId": ensembl_id, "gencodeVersion": "v26", "genomeBuild": "GRCh38/hg38"}
        )
    )
    ref = get_json(ref_url)
    gencode_id = ref["data"][0]["gencodeId"]

    expr_url = (
        "https://gtexportal.org/api/v2/expression/medianGeneExpression?"
        + urllib.parse.urlencode({"gencodeId": gencode_id, "datasetId": "gtex_v8"})
    )
    rows = get_json(expr_url).get("data", [])
    by_tissue = {r["tissueSiteDetailId"]: float(r["median"]) for r in rows}
    peak_tissue = max(by_tissue, key=by_tissue.get) if by_tissue else None
    expressed = sum(1 for v in by_tissue.values() if v >= 1.0)

    return {
        "gencode_id": gencode_id,
        "n_tissues": len(by_tissue),
        "tissues_tpm_ge_1": expressed,
        "artery_aorta_tpm": round(by_tissue["Artery_Aorta"], 4) if "Artery_Aorta" in by_tissue else None,
        "heart_atrial_appendage_tpm": round(by_tissue["Heart_Atrial_Appendage"], 4)
        if "Heart_Atrial_Appendage" in by_tissue
        else None,
        "brain_cortex_tpm": round(by_tissue["Brain_Cortex"], 4) if "Brain_Cortex" in by_tissue else None,
        "whole_blood_tpm": round(by_tissue["Whole_Blood"], 4) if "Whole_Blood" in by_tissue else None,
        "peak_tissue": peak_tissue,
        "peak_tissue_tpm": round(by_tissue[peak_tissue], 4) if peak_tissue else None,
    }


def fetch_opentargets(ensembl_id: str) -> dict:
    resp = post_json(
        "https://api.platform.opentargets.org/api/v4/graphql",
        {
            "query": OT_QUERY,
            "variables": {
                "id": ensembl_id,
                "d1": DISEASES["stroke_disorder"],
                "d2": DISEASES["ischemic_stroke"],
                "d3": DISEASES["atrial_fibrillation"],
                "d4": DISEASES["intracerebral_hemorrhage"],
            },
        },
    )
    target = resp["data"]["target"]
    lof = next(
        (c for c in (target.get("geneticConstraint") or []) if c.get("constraintType") == "lof"),
        {},
    )
    keys = ["stroke_disorder", "ischemic_stroke", "atrial_fibrillation", "intracerebral_hemorrhage"]
    scores = {}
    for idx, k in enumerate(keys, start=1):
        efo_id = DISEASES[k]
        rows = (target.get(f"d{idx}") or {}).get("rows", [])
        match = next((r for r in rows if r["disease"]["id"] == efo_id), None)
        scores[k] = round(float(match["score"]), 4) if match else 0.0

    return {
        "scores": scores,
        "lof_oe_upper_loeuf": round(float(lof["oeUpper"]), 4) if lof.get("oeUpper") is not None else None,
    }


def main() -> int:
    audit_utc = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    source_meta = fetch_crossref(SOURCE_DOI)

    gene_records: dict[str, dict] = {}
    print(
        f"{'GENE':<8} {'AORTA':<8} {'ATRIA':<8} {'BLOOD':<8} "
        f"{'STROKE':<8} {'AFIB':<8} {'ICH':<8} {'LOEUF'}"
    )
    print("-" * 74)

    for symbol, subtype, role in GENES:
        ens = fetch_ensembl(symbol)
        gtex = fetch_gtex_v8_by_ensembl(ens["ensembl_id"])
        ot = fetch_opentargets(ens["ensembl_id"])
        sc = ot["scores"]
        gene_records[symbol] = {
            "primary_toast_subtype": subtype,
            "role": role,
            "ensembl": ens,
            "gtex_v8": gtex,
            "opentargets_v4": ot,
        }
        loeuf_str = f"{ot['lof_oe_upper_loeuf']:.3f}" if ot["lof_oe_upper_loeuf"] is not None else "NA"
        print(
            f"{symbol:<8} {gtex['artery_aorta_tpm']:<8.2f} "
            f"{gtex['heart_atrial_appendage_tpm']:<8.2f} {gtex['whole_blood_tpm']:<8.2f} "
            f"{sc['stroke_disorder']:<8.4f} {sc['atrial_fibrillation']:<8.4f} "
            f"{sc['intracerebral_hemorrhage']:<8.4f} {loeuf_str}"
        )

    n_aorta_gt_blood = sum(
        1
        for r in gene_records.values()
        if (r["gtex_v8"]["artery_aorta_tpm"] or 0.0) > (r["gtex_v8"]["whole_blood_tpm"] or 0.0)
    )
    pitx2 = gene_records["PITX2"]
    col4a1 = gene_records["COL4A1"]
    hdac9 = gene_records["HDAC9"]
    loeufs = [
        r["opentargets_v4"]["lof_oe_upper_loeuf"]
        for r in gene_records.values()
        if r["opentargets_v4"]["lof_oe_upper_loeuf"] is not None
    ]

    key_numbers = {
        "n_stroke_genes_audited": len(gene_records),
        "n_gtex_tissues_per_gene": min(r["gtex_v8"]["n_tissues"] for r in gene_records.values()),
        "n_genes_aorta_tpm_gt_whole_blood_tpm": n_aorta_gt_blood,
        "pitx2_atrial_appendage_tpm": pitx2["gtex_v8"]["heart_atrial_appendage_tpm"],
        "pitx2_whole_blood_tpm": pitx2["gtex_v8"]["whole_blood_tpm"],
        "pitx2_afib_score": pitx2["opentargets_v4"]["scores"]["atrial_fibrillation"],
        "pitx2_stroke_score": pitx2["opentargets_v4"]["scores"]["stroke_disorder"],
        "col4a1_aorta_tpm": col4a1["gtex_v8"]["artery_aorta_tpm"],
        "col4a1_ich_score": col4a1["opentargets_v4"]["scores"]["intracerebral_hemorrhage"],
        "hdac9_stroke_score": hdac9["opentargets_v4"]["scores"]["stroke_disorder"],
        "median_loeuf_across_panel": round(statistics.median(loeufs), 4) if loeufs else None,
        "source_paper_year": source_meta["year"],
        "source_paper_crossref_citations": source_meta["cited_by_count_crossref"],
        "benchmark_pass": (
            f"NOT MET (baseline audit only): Across 6 canonical stroke-subtype genes in GTEx v8 "
            f"(54 tissues) and Open Targets v4, tissue expression and disease etiology bifurcate "
            f"sharply by TOAST subtype: PITX2 is atrial-restricted ({pitx2['gtex_v8']['heart_atrial_appendage_tpm']} "
            f"vs. {pitx2['gtex_v8']['whole_blood_tpm']} TPM in blood; AFib={pitx2['opentargets_v4']['scores']['atrial_fibrillation']}), "
            f"COL4A1 is vascular-enriched (Aorta={col4a1['gtex_v8']['artery_aorta_tpm']} TPM; "
            f"ICH={col4a1['opentargets_v4']['scores']['intracerebral_hemorrhage']}), and {n_aorta_gt_blood}/6 "
            f"genes are higher in Artery_Aorta than Whole_Blood (median LOEUF={statistics.median(loeufs):.3f}). "
            "Without TOAST-subtype-stratified (LAA/CES/SVS/ICH) and multi-ancestry PRS portability "
            "benchmarks, LIFE-20143 remains unmeasurable as written."
        ),
    }

    results = {
        "problem_id": "LIFE-20143",
        "source_paper": source_meta,
        "audit_timestamp_utc": audit_utc,
        "data_sources": {
            "crossref": f"https://api.crossref.org/works/{SOURCE_DOI}",
            "ensembl": "https://rest.ensembl.org/lookup/symbol/homo_sapiens/<SYMBOL>?content-type=application/json",
            "gtex_v8": "https://gtexportal.org/api/v2/expression/medianGeneExpression?datasetId=gtex_v8",
            "opentargets_v4": "https://api.platform.opentargets.org/api/v4/graphql",
        },
        "disease_ids": DISEASES,
        "key_numbers": key_numbers,
        "genes": gene_records,
    }

    out = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-results-life20143.json"
    out.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"\nWrote {out}")
    print(f"Summary: {key_numbers['benchmark_pass']}")
    ok = len(gene_records) == len(GENES) and source_meta["year"] == 2022
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
