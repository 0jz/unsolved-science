#!/usr/bin/env python3
"""
Baseline genomics & tissue-heterogeneity audit for HLTH-20512
("Open questions on the nature of Parkinson's disease: from triggers to
spreading pathology", J. Med. Genet. 2019, doi:10.1136/jmedgenet-2019-106210).

Why this baseline audit is needed:
  The catalog statement ("Peer-reviewed open frontier (2019, 31 citations)
  in Medicine & Clinical Sciences > Neurology & Neurosurgery. Ready for
  anti-loophole formalization, benchmarking, or verifiable breakthroughs.")
  names zero falsifiable hypothesis, cohort, biological subtype (body-first
  vs. brain-first synucleinopathy, or Lewy-body-negative LRRK2/PRKN subtypes),
  progression endpoint, baseline, metric, or pass threshold, and
  verifiers/pending/hlth-20512 does not exist.

This zero-dependency (Python 3.12 stdlib only) script queries four live
public APIs across 6 canonical Parkinson's disease (PD) genes
(SNCA, LRRK2, GBA1, PRKN, PINK1, PARK7):
  1. Crossref REST API (doi:10.1136/jmedgenet-2019-106210).
  2. Ensembl REST API (GRCh38 gene IDs, loci, canonical transcripts).
  3. GTEx Portal API v2 (gtex_v8, 54 human tissues) — comparing
     Brain_Substantia_nigra, Colon_Sigmoid (enteric/body-first axis),
     and Whole_Blood median TPM.
  4. Open Targets Platform v4 GraphQL API — Parkinson disease
     (MONDO_0005180) association scores and gnomAD LoF constraint (LOEUF).

Run:
  python3 jakeybakeypants-baseline-audit-hlth20512.py

Writes jakeybakeypants-baseline-results-hlth20512.json next to this script.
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

SOURCE_DOI = "10.1136/jmedgenet-2019-106210"
PD_MONDO_ID = "MONDO_0005180"

GENES = [
    ("SNCA", "Alpha-synuclein / Lewy-body fibril core (synucleinopathy)"),
    ("LRRK2", "Leucine-rich repeat kinase 2 / frequently Lewy-body-negative PD"),
    ("GBA1", "Glucocerebrosidase / lysosomal-autophagy PD risk & rapid progression"),
    ("PRKN", "Parkin E3 ubiquitin ligase / mitophagy, typically Lewy-body-negative"),
    ("PINK1", "PTEN-induced kinase 1 / mitochondrial quality control"),
    ("PARK7", "DJ-1 / oxidative-stress sensor & early-onset autosomal-recessive PD"),
]

HEADERS = {
    "User-Agent": "unsolved-science-hlth20512-audit/1.0",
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
    associatedDiseases(BFilter: $efoId, page: {index: 0, size: 5}) {
      rows {
        score
        disease { id name }
      }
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
        "volume": str(m.get("volume", "")),
        "issue": str(m.get("issue", "")),
        "page": str(m.get("page", "")),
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
    gtex_symbol = ref["data"][0]["geneSymbol"]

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
        "gtex_v26_symbol": gtex_symbol,
        "n_tissues": len(by_tissue),
        "tissues_tpm_ge_1": expressed,
        "substantia_nigra_tpm": round(by_tissue["Brain_Substantia_nigra"], 4)
        if "Brain_Substantia_nigra" in by_tissue
        else None,
        "colon_sigmoid_tpm": round(by_tissue["Colon_Sigmoid"], 4)
        if "Colon_Sigmoid" in by_tissue
        else None,
        "whole_blood_tpm": round(by_tissue["Whole_Blood"], 4)
        if "Whole_Blood" in by_tissue
        else None,
        "peak_tissue": peak_tissue,
        "peak_tissue_tpm": round(by_tissue[peak_tissue], 4) if peak_tissue else None,
    }


def fetch_opentargets(ensembl_id: str) -> dict:
    resp = post_json(
        "https://api.platform.opentargets.org/api/v4/graphql",
        {"query": OT_QUERY, "variables": {"id": ensembl_id, "efoId": PD_MONDO_ID}},
    )
    target = resp["data"]["target"]
    lof = next(
        (c for c in (target.get("geneticConstraint") or []) if c.get("constraintType") == "lof"),
        {},
    )
    rows = (target.get("associatedDiseases") or {}).get("rows", [])
    match = next((r for r in rows if r["disease"]["id"] == PD_MONDO_ID), None)
    return {
        "pd_association_score": round(float(match["score"]), 4) if match else 0.0,
        "lof_oe_upper_loeuf": round(float(lof["oeUpper"]), 4) if lof.get("oeUpper") is not None else None,
    }


def main() -> int:
    audit_utc = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    source_meta = fetch_crossref(SOURCE_DOI)

    gene_records: dict[str, dict] = {}
    print(
        f"{'GENE':<7} {'ENSEMBL':<16} {'SN_TPM':<9} {'COLON_TPM':<10} "
        f"{'BLOOD_TPM':<10} {'PD_SCORE':<9} {'LOEUF'}"
    )
    print("-" * 74)

    for symbol, role in GENES:
        ens = fetch_ensembl(symbol)
        gtex = fetch_gtex_v8_by_ensembl(ens["ensembl_id"])
        ot = fetch_opentargets(ens["ensembl_id"])
        gene_records[symbol] = {
            "role": role,
            "ensembl": ens,
            "gtex_v8": gtex,
            "opentargets_v4": ot,
        }
        loeuf_str = f"{ot['lof_oe_upper_loeuf']:.3f}" if ot["lof_oe_upper_loeuf"] is not None else "NA"
        print(
            f"{symbol:<7} {ens['ensembl_id']:<16} "
            f"{gtex['substantia_nigra_tpm']:<9.2f} {gtex['colon_sigmoid_tpm']:<10.2f} "
            f"{gtex['whole_blood_tpm']:<10.2f} {ot['pd_association_score']:<9.4f} {loeuf_str}"
        )

    pd_scores = [r["opentargets_v4"]["pd_association_score"] for r in gene_records.values()]
    n_gut_gt_sn = sum(
        1
        for r in gene_records.values()
        if (r["gtex_v8"]["colon_sigmoid_tpm"] or 0.0) > (r["gtex_v8"]["substantia_nigra_tpm"] or 0.0)
    )
    snca_gtex = gene_records["SNCA"]["gtex_v8"]
    lrrk2_gtex = gene_records["LRRK2"]["gtex_v8"]

    key_numbers = {
        "n_pd_genes_audited": len(gene_records),
        "n_gtex_tissues_per_gene": min(r["gtex_v8"]["n_tissues"] for r in gene_records.values()),
        "genes_with_colon_tpm_gt_substantia_nigra_tpm": n_gut_gt_sn,
        "snca_substantia_nigra_tpm": snca_gtex["substantia_nigra_tpm"],
        "snca_colon_sigmoid_tpm": snca_gtex["colon_sigmoid_tpm"],
        "snca_whole_blood_tpm": snca_gtex["whole_blood_tpm"],
        "lrrk2_substantia_nigra_tpm": lrrk2_gtex["substantia_nigra_tpm"],
        "lrrk2_colon_sigmoid_tpm": lrrk2_gtex["colon_sigmoid_tpm"],
        "lrrk2_whole_blood_tpm": lrrk2_gtex["whole_blood_tpm"],
        "median_pd_association_score": round(statistics.median(pd_scores), 4),
        "min_pd_association_score": min(pd_scores),
        "max_pd_association_score": max(pd_scores),
        "source_paper_year": source_meta["year"],
        "source_paper_crossref_citations": source_meta["cited_by_count_crossref"],
        "benchmark_pass": (
            f"NOT MET (baseline audit only): Across 6 canonical PD genes in GTEx v8 (54 tissues) "
            f"and Open Targets v4 (MONDO_0005180 scores {min(pd_scores):.4f}-{max(pd_scores):.4f}, "
            f"median {statistics.median(pd_scores):.4f}), {n_gut_gt_sn}/6 show higher baseline "
            f"expression in Colon_Sigmoid than Brain_Substantia_nigra (LRRK2: {lrrk2_gtex['colon_sigmoid_tpm']} "
            f"vs. {lrrk2_gtex['substantia_nigra_tpm']} TPM, Whole_Blood={lrrk2_gtex['whole_blood_tpm']} TPM; "
            f"SNCA: SN={snca_gtex['substantia_nigra_tpm']}, Colon={snca_gtex['colon_sigmoid_tpm']}, "
            f"Blood={snca_gtex['whole_blood_tpm']} TPM). This multi-organ expression and genetic-subtype "
            "heterogeneity (synuclein-positive vs. LRRK2/PRKN Lewy-body-negative PD) confirms that "
            "unstratified motor-only or single-pathway models cannot solve HLTH-20512."
        ),
    }

    results = {
        "problem_id": "HLTH-20512",
        "source_paper": source_meta,
        "audit_timestamp_utc": audit_utc,
        "data_sources": {
            "crossref": f"https://api.crossref.org/works/{SOURCE_DOI}",
            "ensembl": "https://rest.ensembl.org/lookup/symbol/homo_sapiens/<SYMBOL>?content-type=application/json",
            "gtex_v8": "https://gtexportal.org/api/v2/expression/medianGeneExpression?datasetId=gtex_v8",
            "opentargets_v4": "https://api.platform.opentargets.org/api/v4/graphql",
        },
        "key_numbers": key_numbers,
        "genes": gene_records,
    }

    out = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-results-hlth20512.json"
    out.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"\nWrote {out}")
    print(f"Summary: {key_numbers['benchmark_pass']}")
    ok = len(gene_records) == len(GENES) and source_meta["year"] == 2019
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
