#!/usr/bin/env python3
"""
Baseline hepatology genomics audit for HLTH-20460
("Nonalcoholic fatty liver disease, metabolic risk factors, and
hepatocellular carcinoma: An open question", World J. Gastroenterol.
21(14):4103-4115, 2015, doi:10.3748/wjg.v21.i14.4103).

Why this baseline audit is needed:
  The catalog statement ("Peer-reviewed open frontier (2015, 182 citations)
  in Medicine & Clinical Sciences > Gastroenterology & Hepatology. Ready
  for anti-loophole formalization, benchmarking, or verifiable breakthroughs.")
  names zero falsifiable hypothesis, cohort, fibrosis/cirrhosis stratification
  (non-cirrhotic F0-F3 vs. cirrhotic F4 MASLD/NAFLD), surveillance endpoint
  (early-stage BCLC 0/A HCC detection & mortality), baseline, metric, or pass
  threshold, and verifiers/pending/hlth-20460 does not exist.

This zero-dependency (Python 3.12 stdlib only) script queries four live
public APIs across 6 canonical MASLD/NAFLD-to-HCC genes:
  Steatosis / fibrosis-risk modifiers: PNPLA3, TM6SF2, MBOAT7, HSD17B13
  Somatic / oncogenic HCC drivers:     TERT, TP53

APIs queried:
  1. Crossref REST API (doi:10.3748/wjg.v21.i14.4103).
  2. Ensembl REST API (GRCh38 gene IDs, loci, canonical transcripts).
  3. GTEx Portal API v2 (gtex_v8, 54 human tissues): Liver vs. Whole_Blood
     median TPM.
  4. Open Targets Platform v4 GraphQL API: association scores with
     non-alcoholic fatty liver (EFO_1001248) and hepatocellular carcinoma
     (MONDO_0007256), plus gnomAD LoF constraint (LOEUF).

Run:
  python3 jakeybakeypants-baseline-audit-hlth20460.py

Writes jakeybakeypants-baseline-results-hlth20460.json next to this script.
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

SOURCE_DOI = "10.3748/wjg.v21.i14.4103"
NAFLD_ID = "EFO_1001248"
HCC_ID = "MONDO_0007256"

GENES = [
    ("PNPLA3", "MASLD_steatosis_modifier", "I148M lipid-droplet remodeling / steatosis, fibrosis & HCC risk"),
    ("TM6SF2", "MASLD_steatosis_modifier", "E167K VLDL secretion / hepatic steatosis & fibrosis"),
    ("MBOAT7", "MASLD_steatosis_modifier", "Phospholipid acyltransferase / MASLD fibrosis & HCC risk"),
    ("HSD17B13", "MASLD_steatosis_modifier", "Loss-of-function protective modifier against MASH/cirrhosis/HCC"),
    ("TERT", "HCC_oncogenic_driver", "Telomerase promoter mutation / earliest somatic driver in HCC"),
    ("TP53", "HCC_oncogenic_driver", "Tumor suppressor / major somatic driver in HCC progression"),
]

HEADERS = {
    "User-Agent": "unsolved-science-hlth20460-audit/1.0",
    "Accept": "application/json",
}

OT_QUERY = """
query($id: String!, $d1: String!, $d2: String!) {
  target(ensemblId: $id) {
    id
    approvedSymbol
    geneticConstraint {
      constraintType
      oe
      oeUpper
      score
    }
    nafld: associatedDiseases(BFilter: $d1, page: {index: 0, size: 5}) {
      rows { score disease { id name } }
    }
    hcc: associatedDiseases(BFilter: $d2, page: {index: 0, size: 5}) {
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
        "liver_tpm": round(by_tissue["Liver"], 4) if "Liver" in by_tissue else None,
        "whole_blood_tpm": round(by_tissue["Whole_Blood"], 4) if "Whole_Blood" in by_tissue else None,
        "peak_tissue": peak_tissue,
        "peak_tissue_tpm": round(by_tissue[peak_tissue], 4) if peak_tissue else None,
    }


def fetch_opentargets(ensembl_id: str) -> dict:
    resp = post_json(
        "https://api.platform.opentargets.org/api/v4/graphql",
        {"query": OT_QUERY, "variables": {"id": ensembl_id, "d1": NAFLD_ID, "d2": HCC_ID}},
    )
    target = resp["data"]["target"]
    lof = next(
        (c for c in (target.get("geneticConstraint") or []) if c.get("constraintType") == "lof"),
        {},
    )
    nafld_rows = (target.get("nafld") or {}).get("rows", [])
    hcc_rows = (target.get("hcc") or {}).get("rows", [])
    nafld_m = next((r for r in nafld_rows if r["disease"]["id"] == NAFLD_ID), None)
    hcc_m = next((r for r in hcc_rows if r["disease"]["id"] == HCC_ID), None)
    return {
        "nafld_score": round(float(nafld_m["score"]), 4) if nafld_m else 0.0,
        "hcc_score": round(float(hcc_m["score"]), 4) if hcc_m else 0.0,
        "lof_oe_upper_loeuf": round(float(lof["oeUpper"]), 4) if lof.get("oeUpper") is not None else None,
    }


def main() -> int:
    audit_utc = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    source_meta = fetch_crossref(SOURCE_DOI)

    gene_records: dict[str, dict] = {}
    print(
        f"{'GENE':<9} {'GROUP':<25} {'LIVER_TPM':<10} {'BLOOD_TPM':<10} "
        f"{'NAFLD':<8} {'HCC':<8} {'LOEUF'}"
    )
    print("-" * 80)

    for symbol, group, role in GENES:
        ens = fetch_ensembl(symbol)
        gtex = fetch_gtex_v8_by_ensembl(ens["ensembl_id"])
        ot = fetch_opentargets(ens["ensembl_id"])
        gene_records[symbol] = {
            "group": group,
            "role": role,
            "ensembl": ens,
            "gtex_v8": gtex,
            "opentargets_v4": ot,
        }
        loeuf_str = f"{ot['lof_oe_upper_loeuf']:.3f}" if ot["lof_oe_upper_loeuf"] is not None else "NA"
        print(
            f"{symbol:<9} {group:<25} {gtex['liver_tpm']:<10.2f} "
            f"{gtex['whole_blood_tpm']:<10.2f} {ot['nafld_score']:<8.4f} "
            f"{ot['hcc_score']:<8.4f} {loeuf_str}"
        )

    n_both = sum(
        1
        for r in gene_records.values()
        if r["opentargets_v4"]["nafld_score"] > 0.0 and r["opentargets_v4"]["hcc_score"] > 0.0
    )
    n_liver_gt_blood = sum(
        1
        for r in gene_records.values()
        if (r["gtex_v8"]["liver_tpm"] or 0.0) > (r["gtex_v8"]["whole_blood_tpm"] or 0.0)
    )
    pnpla3 = gene_records["PNPLA3"]
    hsd = gene_records["HSD17B13"]
    tert = gene_records["TERT"]
    tp53 = gene_records["TP53"]

    key_numbers = {
        "n_genes_audited": len(gene_records),
        "n_gtex_tissues_per_gene": min(r["gtex_v8"]["n_tissues"] for r in gene_records.values()),
        "n_genes_associated_with_both_nafld_and_hcc": n_both,
        "n_genes_liver_tpm_gt_whole_blood_tpm": n_liver_gt_blood,
        "pnpla3_liver_tpm": pnpla3["gtex_v8"]["liver_tpm"],
        "pnpla3_whole_blood_tpm": pnpla3["gtex_v8"]["whole_blood_tpm"],
        "pnpla3_nafld_score": pnpla3["opentargets_v4"]["nafld_score"],
        "pnpla3_hcc_score": pnpla3["opentargets_v4"]["hcc_score"],
        "hsd17b13_liver_tpm": hsd["gtex_v8"]["liver_tpm"],
        "hsd17b13_whole_blood_tpm": hsd["gtex_v8"]["whole_blood_tpm"],
        "tert_hcc_score": tert["opentargets_v4"]["hcc_score"],
        "tp53_hcc_score": tp53["opentargets_v4"]["hcc_score"],
        "median_hcc_score": round(
            statistics.median(r["opentargets_v4"]["hcc_score"] for r in gene_records.values()), 4
        ),
        "source_paper_year": source_meta["year"],
        "source_paper_crossref_citations": source_meta["cited_by_count_crossref"],
        "benchmark_pass": (
            f"NOT MET (baseline audit only): Across 6 canonical MASLD/NAFLD-to-HCC genes in GTEx v8 "
            f"(54 tissues) and Open Targets v4, {n_both}/6 are associated with BOTH NAFLD (EFO_1001248) "
            f"and HCC (MONDO_0007256) (PNPLA3: NAFLD={pnpla3['opentargets_v4']['nafld_score']}, "
            f"HCC={pnpla3['opentargets_v4']['hcc_score']}; TERT HCC={tert['opentargets_v4']['hcc_score']}; "
            f"TP53 HCC={tp53['opentargets_v4']['hcc_score']}), while key steatosis/fibrosis modifiers are "
            f"strongly liver-restricted vs. Whole_Blood (HSD17B13: {hsd['gtex_v8']['liver_tpm']} vs. "
            f"{hsd['gtex_v8']['whole_blood_tpm']} TPM; PNPLA3: {pnpla3['gtex_v8']['liver_tpm']} vs. "
            f"{pnpla3['gtex_v8']['whole_blood_tpm']} TPM). Without prospective non-cirrhotic (F0-F3) vs. "
            "cirrhotic (F4) HCC incidence stratification and early-stage BCLC 0/A surveillance metrics, "
            "HLTH-20460 remains unmeasurable as written."
        ),
    }

    results = {
        "problem_id": "HLTH-20460",
        "source_paper": source_meta,
        "audit_timestamp_utc": audit_utc,
        "data_sources": {
            "crossref": f"https://api.crossref.org/works/{SOURCE_DOI}",
            "ensembl": "https://rest.ensembl.org/lookup/symbol/homo_sapiens/<SYMBOL>?content-type=application/json",
            "gtex_v8": "https://gtexportal.org/api/v2/expression/medianGeneExpression?datasetId=gtex_v8",
            "opentargets_v4": "https://api.platform.opentargets.org/api/v4/graphql",
        },
        "disease_ids": {"nafld": NAFLD_ID, "hcc": HCC_ID},
        "key_numbers": key_numbers,
        "genes": gene_records,
    }

    out = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-results-hlth20460.json"
    out.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"\nWrote {out}")
    print(f"Summary: {key_numbers['benchmark_pass']}")
    ok = len(gene_records) == len(GENES) and source_meta["year"] == 2015
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
