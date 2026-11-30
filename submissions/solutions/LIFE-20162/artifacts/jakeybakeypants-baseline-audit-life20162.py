#!/usr/bin/env python3
"""
Baseline genomics audit for LIFE-20162 ("Biological Aging Is No Longer an
Unsolved Problem", Hayflick, Ann. N.Y. Acad. Sci. 1100:1-13, 2007,
doi:10.1196/annals.1395.001).

Source paper summary:
  Leonard Hayflick (2007) argues that biological aging is *not* an unsolved
  problem: aging arises from stochastic thermodynamic loss of molecular
  fidelity (entropy), whereas longevity determination (molecular turnover,
  repair, and replacement fidelity) is governed by the genome. The essay
  proposes no single falsifiable hypothesis, cohort, organism, tissue,
  dataset, baseline, metric, or pass threshold, though it ends with one
  open empirical question: what biomolecular changes drive higher-order
  aging phenotypes and increase vulnerability to age-associated pathology.
  Note also that LIFE-20165 (Holliday, Ann. N.Y. Acad. Sci. 1067:1-9, 2006,
  doi:10.1196/annals.1354.002) is a near-duplicate catalog entry harvested
  from the same journal by title-keyword matching.

This script builds a reproducible, zero-dependency (Python 3.12 stdlib only)
human genomics baseline for six canonical aging, cellular-senescence, and
longevity-maintenance hallmark genes (CDKN2A, TP53, TERT, LMNA, SIRT1, FOXO3)
by querying three public genomics APIs live:
  1. Ensembl REST API (GRCh38 gene IDs, loci, canonical transcripts)
  2. GTEx Portal API v2 (gtex_v8, 54 non-diseased human tissues median TPM)
  3. Open Targets Platform API v4 GraphQL (gnomAD LoF constraint LOEUF/pLI
     and human disease-association counts)

Why this baseline matters for LIFE-20162-B1:
  - Quantifies evolutionary constraint (LOEUF) on human longevity/maintenance
    loci and their heavy entanglement with human disease associations.
  - Quantifies tissue-specificity across 54 GTEx tissues (including Whole_Blood
    and Cells_Cultured_fibroblasts, the Hayflick replicative-senescence model),
    demonstrating why blood-only or single-tissue fits cannot generalize to
    multi-organ human biological aging.

Run:
  python3 jakeybakeypants-baseline-audit-life20162.py

Writes jakeybakeypants-baseline-results-life20162.json next to this script.
Exits 0 only if all 6 hallmark genes return valid Ensembl, GTEx v8 (>=50
tissues), and Open Targets v4 records.
"""
from __future__ import annotations

import datetime
import json
import pathlib
import statistics
import urllib.parse
import urllib.request

GENES = [
    ("CDKN2A", "Cellular senescence / p16INK4a-p14ARF cell-cycle arrest"),
    ("TP53", "DNA damage response / genomic stability & senescence"),
    ("TERT", "Telomerase reverse transcriptase / telomere maintenance"),
    ("LMNA", "Nuclear lamina integrity / Hutchinson-Gilford progeria"),
    ("SIRT1", "NAD+-dependent deacetylase / metabolic & chromatin maintenance"),
    ("FOXO3", "Insulin/IGF-1 longevity transcription factor"),
]

HEADERS = {
    "User-Agent": "unsolved-science-life20162-audit/1.0",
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
    associatedDiseases(page: {index: 0, size: 3}) {
      count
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


def fetch_ensembl(symbol: str) -> dict:
    url = f"https://rest.ensembl.org/lookup/symbol/homo_sapiens/{urllib.parse.quote(symbol)}?content-type=application/json"
    d = get_json(url)
    return {
        "ensembl_id": d["id"],
        "chromosome": str(d["seq_region_name"]),
        "start": int(d["start"]),
        "end": int(d["end"]),
        "strand": int(d["strand"]),
        "biotype": str(d["biotype"]),
        "canonical_transcript": str(d.get("canonical_transcript", "")),
        "assembly": str(d.get("assembly_name", "GRCh38")),
    }


def fetch_gtex_v8(symbol: str) -> dict:
    ref_url = (
        "https://gtexportal.org/api/v2/reference/gene?"
        + urllib.parse.urlencode(
            {"geneId": symbol, "gencodeVersion": "v26", "genomeBuild": "GRCh38/hg38"}
        )
    )
    ref = get_json(ref_url)
    matches = [g for g in ref.get("data", []) if g.get("geneSymbol") == symbol]
    if not matches:
        matches = ref.get("data", [])
    gencode_id = matches[0]["gencodeId"]

    expr_url = (
        "https://gtexportal.org/api/v2/expression/medianGeneExpression?"
        + urllib.parse.urlencode({"gencodeId": gencode_id, "datasetId": "gtex_v8"})
    )
    rows = get_json(expr_url).get("data", [])
    by_tissue = {r["tissueSiteDetailId"]: float(r["median"]) for r in rows}
    values = list(by_tissue.values())
    peak_tissue = max(by_tissue, key=by_tissue.get) if by_tissue else None
    expressed_tissues = sum(1 for v in values if v >= 1.0)

    return {
        "gencode_id": gencode_id,
        "dataset": "gtex_v8",
        "n_tissues": len(by_tissue),
        "tissues_tpm_ge_1": expressed_tissues,
        "pct_tissues_tpm_ge_1": round(100.0 * expressed_tissues / len(by_tissue), 2) if by_tissue else 0.0,
        "median_tpm_across_tissues": round(statistics.median(values), 4) if values else None,
        "whole_blood_tpm": round(by_tissue["Whole_Blood"], 4) if "Whole_Blood" in by_tissue else None,
        "cultured_fibroblasts_tpm": round(by_tissue["Cells_Cultured_fibroblasts"], 4)
        if "Cells_Cultured_fibroblasts" in by_tissue
        else None,
        "peak_tissue": peak_tissue,
        "peak_tissue_tpm": round(by_tissue[peak_tissue], 4) if peak_tissue else None,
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
    assoc = target.get("associatedDiseases") or {}
    top_diseases = [
        {
            "disease_id": r["disease"]["id"],
            "name": r["disease"]["name"],
            "score": round(float(r["score"]), 4),
        }
        for r in assoc.get("rows", [])
    ]
    return {
        "lof_oe": round(float(lof["oe"]), 4) if lof.get("oe") is not None else None,
        "lof_oe_upper_loeuf": round(float(lof["oeUpper"]), 4) if lof.get("oeUpper") is not None else None,
        "lof_pli_score": round(float(lof["score"]), 4) if lof.get("score") is not None else None,
        "associated_diseases_count": int(assoc.get("count", 0)),
        "top_associated_diseases": top_diseases,
    }


def main() -> int:
    audit_utc = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    gene_records: dict[str, dict] = {}
    ok_all = True

    print(
        f"{'GENE':<8} {'ENSEMBL':<16} {'TISSUES>=1TPM':<15} "
        f"{'BLOOD_TPM':<10} {'FIBRO_TPM':<10} {'LOEUF':<8} {'DISEASES':<8}"
    )
    print("-" * 82)

    for symbol, hallmark_role in GENES:
        ens = fetch_ensembl(symbol)
        gtex = fetch_gtex_v8(symbol)
        ot = fetch_opentargets(ens["ensembl_id"])
        gene_records[symbol] = {
            "hallmark_role": hallmark_role,
            "ensembl": ens,
            "gtex_v8": gtex,
            "opentargets_v4": ot,
        }
        if gtex["n_tissues"] < 50 or ot["associated_diseases_count"] <= 0:
            ok_all = False

        loeuf_str = f"{ot['lof_oe_upper_loeuf']:.3f}" if ot["lof_oe_upper_loeuf"] is not None else "NA"
        blood_str = f"{gtex['whole_blood_tpm']:.2f}" if gtex["whole_blood_tpm"] is not None else "NA"
        fibro_str = f"{gtex['cultured_fibroblasts_tpm']:.2f}" if gtex["cultured_fibroblasts_tpm"] is not None else "NA"
        print(
            f"{symbol:<8} {ens['ensembl_id']:<16} "
            f"{gtex['tissues_tpm_ge_1']:>2}/{gtex['n_tissues']:<2} ({gtex['pct_tissues_tpm_ge_1']:>5.1f}%)  "
            f"{blood_str:<10} {fibro_str:<10} {loeuf_str:<8} {ot['associated_diseases_count']:<8}"
        )

    loeuf_vals = [
        r["opentargets_v4"]["lof_oe_upper_loeuf"]
        for r in gene_records.values()
        if r["opentargets_v4"]["lof_oe_upper_loeuf"] is not None
    ]
    disease_counts = [r["opentargets_v4"]["associated_diseases_count"] for r in gene_records.values()]
    blood_expressed = [
        sym for sym, r in gene_records.items() if (r["gtex_v8"]["whole_blood_tpm"] or 0.0) >= 1.0
    ]
    strictly_constrained = [
        sym
        for sym, r in gene_records.items()
        if (r["opentargets_v4"]["lof_oe_upper_loeuf"] or 9.9) < 0.6
    ]

    key_numbers = {
        "n_hallmark_genes_audited": len(gene_records),
        "n_gtex_tissues_per_gene": min(r["gtex_v8"]["n_tissues"] for r in gene_records.values()),
        "genes_expressed_in_whole_blood_tpm_ge_1": len(blood_expressed),
        "genes_expressed_in_whole_blood_list": blood_expressed,
        "cdkn2a_whole_blood_tpm": gene_records["CDKN2A"]["gtex_v8"]["whole_blood_tpm"],
        "cdkn2a_cultured_fibroblasts_tpm": gene_records["CDKN2A"]["gtex_v8"]["cultured_fibroblasts_tpm"],
        "tert_tissues_tpm_ge_1": gene_records["TERT"]["gtex_v8"]["tissues_tpm_ge_1"],
        "tert_whole_blood_tpm": gene_records["TERT"]["gtex_v8"]["whole_blood_tpm"],
        "median_loeuf_across_panel": round(statistics.median(loeuf_vals), 4) if loeuf_vals else None,
        "strictly_constrained_genes_loeuf_lt_0_6": len(strictly_constrained),
        "strictly_constrained_genes_list": strictly_constrained,
        "median_associated_diseases_per_gene": int(statistics.median(disease_counts)),
        "min_associated_diseases_in_panel": min(disease_counts),
        "max_associated_diseases_in_panel": max(disease_counts),
        "benchmark_pass": (
            "NOT MET (baseline audit only): LIFE-20162 as cataloged has no falsifiable "
            "genomic hypothesis, dataset, baseline, or pass criterion. Across the 6 canonical "
            "human aging/senescence hallmark genes in GTEx v8 (54 tissues) and Open Targets v4, "
            f"only {len(blood_expressed)}/6 have median TPM >= 1.0 in Whole_Blood "
            f"(CDKN2A={gene_records['CDKN2A']['gtex_v8']['whole_blood_tpm']} TPM vs. "
            f"{gene_records['CDKN2A']['gtex_v8']['cultured_fibroblasts_tpm']} TPM in cultured fibroblasts; "
            f"TERT={gene_records['TERT']['gtex_v8']['tissues_tpm_ge_1']}/54 tissues >= 1 TPM), "
            f"and every gene is entangled with {min(disease_counts)}-{max(disease_counts)} human disease "
            "associations, confirming that single-tissue clocks or unvalidated aging narratives cannot "
            "satisfy a multi-tissue, disease-confounder-controlled human aging genomics benchmark."
        ),
    }

    results = {
        "problem_id": "LIFE-20162",
        "source_paper": "Hayflick L. Biological Aging Is No Longer an Unsolved Problem. Ann. N.Y. Acad. Sci. 1100:1-13 (2007), doi:10.1196/annals.1395.001",
        "near_duplicate_catalog_entry": "LIFE-20165 (Holliday R., Ann. N.Y. Acad. Sci. 1067:1-9, 2006, doi:10.1196/annals.1354.002)",
        "audit_timestamp_utc": audit_utc,
        "data_sources": {
            "ensembl": "https://rest.ensembl.org/lookup/symbol/homo_sapiens/<SYMBOL>?content-type=application/json",
            "gtex_v8": "https://gtexportal.org/api/v2/expression/medianGeneExpression?datasetId=gtex_v8",
            "opentargets_v4": "https://api.platform.opentargets.org/api/v4/graphql",
        },
        "key_numbers": key_numbers,
        "genes": gene_records,
    }

    out = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-results-life20162.json"
    out.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"\nWrote {out}")
    print(f"Summary: {key_numbers['benchmark_pass']}")
    return 0 if ok_all else 1


if __name__ == "__main__":
    raise SystemExit(main())
