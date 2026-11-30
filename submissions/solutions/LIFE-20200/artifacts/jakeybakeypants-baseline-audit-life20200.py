#!/usr/bin/env python3
"""
Baseline multi-database audit for LIFE-20200:
"Senescence: Still an Unsolved Problem of Biology" (Roper, Capdevila &
Salguero-Gomez, 2020, doi:10.22541/au.158022351.12611212).

Zero-dependency Python 3.12 script querying live public APIs across six
canonical cellular senescence and SASP marker genes:
  - CDKN2A (p16INK4a / ARF cell-cycle arrest)
  - CDKN1A (p21CIP1 / WAF1 cell-cycle arrest)
  - LMNB1  (nuclear lamina integrity; typically downregulated in senescence)
  - SERPINE1 (PAI-1, core SASP & fibrotic mediator)
  - IL6    (pro-inflammatory SASP cytokine)
  - MMP3   (SASP extracellular-matrix metalloproteinase)

Live APIs queried:
  1. Crossref REST API (source DOI metadata)
  2. Ensembl REST API (GRCh38 gene IDs, genomic coordinates, canonical transcripts)
  3. GTEx Portal API v2 (datasetId=gtex_v8, 54 non-diseased human tissues)
  4. Open Targets Platform v4 GraphQL API (disease associations & tractability)

Run:
  /opt/homebrew/bin/python3.12 submissions/solutions/LIFE-20200/artifacts/jakeybakeypants-baseline-audit-life20200.py

Writes jakeybakeypants-baseline-audit-life20200-results.json alongside this script.
Exits 0 only if all 6 genes resolve across Ensembl, GTEx v8, and Open Targets v4.
"""
from __future__ import annotations

import datetime
import json
import math
import pathlib
import statistics
import urllib.request

USER_AGENT = "unsolved-science-life20200-spec-audit/1.0"
SOURCE_DOI = "10.22541/au.158022351.12611212"

SENESCENCE_PANEL = [
    ("CDKN2A", "cell_cycle_arrest_up", "p16INK4a/ARF CDK inhibitor; tumor suppressor"),
    ("CDKN1A", "cell_cycle_arrest_up", "p21CIP1/WAF1 p53-dependent CDK inhibitor"),
    ("LMNB1", "nuclear_lamina_down", "Lamin B1; downregulated upon senescence entry"),
    ("SERPINE1", "sasp_fibrosis_up", "PAI-1; core SASP and tissue-fibrosis driver"),
    ("IL6", "sasp_cytokine_up", "Interleukin-6; pleiotropic inflammatory SASP factor"),
    ("MMP3", "sasp_protease_up", "Stromelysin-1; SASP matrix-remodeling protease"),
]


def http_get_json(url: str) -> dict:
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    with urllib.request.urlopen(req, timeout=30) as resp:
        return json.load(resp)


def http_post_json(url: str, payload: dict) -> dict:
    data = json.dumps(payload).encode("utf-8")
    req = urllib.request.Request(
        url,
        data=data,
        headers={"Content-Type": "application/json", "User-Agent": USER_AGENT},
    )
    with urllib.request.urlopen(req, timeout=30) as resp:
        return json.load(resp)


def fetch_source_paper() -> dict:
    msg = http_get_json(f"https://api.crossref.org/works/{SOURCE_DOI}")["message"]
    authors = [
        f"{a.get('given', '')} {a.get('family', '')}".strip()
        for a in (msg.get("author") or [])
    ]
    pub = msg.get("published") or msg.get("issued") or {}
    date_parts = (pub.get("date-parts") or [[None]])[0]
    return {
        "doi": SOURCE_DOI,
        "url": f"https://doi.org/{SOURCE_DOI}",
        "title": (msg.get("title") or [""])[0],
        "authors": authors,
        "published_date": "-".join(f"{x:02d}" for x in date_parts if x is not None),
        "citation_count_crossref": msg.get("is-referenced-by-count"),
    }


def fetch_ensembl(symbol: str) -> dict:
    url = f"https://rest.ensembl.org/lookup/symbol/homo_sapiens/{symbol}?content-type=application/json"
    d = http_get_json(url)
    return {
        "ensembl_id": d["id"],
        "chromosome": d.get("seq_region_name"),
        "start": d.get("start"),
        "end": d.get("end"),
        "strand": d.get("strand"),
        "biotype": d.get("biotype"),
        "canonical_transcript": d.get("canonical_transcript"),
    }


def fetch_gtex_v8(symbol: str) -> dict:
    ref = http_get_json(
        f"https://gtexportal.org/api/v2/reference/gene?geneId={symbol}&datasetId=gtex_v8"
    )
    matches = [r for r in ref.get("data", []) if r.get("geneSymbol", "").upper() == symbol.upper()]
    gencode_id = (matches[0] if matches else ref["data"][0])["gencodeId"]
    expr = http_get_json(
        f"https://gtexportal.org/api/v2/expression/medianGeneExpression?gencodeId={gencode_id}&datasetId=gtex_v8"
    )["data"]
    pairs = sorted(
        [(float(x["median"]), x["tissueSiteDetailId"]) for x in expr],
        key=lambda t: t[0],
        reverse=True,
    )
    vals = [v for v, _ in pairs]
    mean_v = statistics.mean(vals)
    sd_v = statistics.pstdev(vals)
    cv = (sd_v / mean_v) if mean_v > 0 else 0.0
    max_v, max_t = pairs[0]
    min_v, min_t = pairs[-1]
    pos_vals = [v for v in vals if v > 0]
    min_pos = min(pos_vals) if pos_vals else 0.0
    # Use max / min_positive_tpm (or max / 0.01 floor if min_pos < 0.01) for stable fold range
    fold_range = round(max_v / max(min_pos, 0.01), 1)
    # Yanai tissue-specificity index tau = sum(1 - x_i / x_max) / (n - 1)
    tau = sum(1.0 - (v / max_v) for v in vals) / (len(vals) - 1) if max_v > 0 and len(vals) > 1 else 0.0
    return {
        "gencode_id": gencode_id,
        "dataset": "gtex_v8",
        "tissue_count": len(vals),
        "max_tpm": round(max_v, 3),
        "max_tissue": max_t,
        "median_across_tissues_tpm": round(statistics.median(vals), 3),
        "min_tpm": round(min_v, 4),
        "min_tissue": min_t,
        "cv_across_tissues": round(cv, 3),
        "yanai_tau_specificity": round(tau, 3),
        "max_to_min_fold_range_floored_0p01": fold_range,
        "top_3_tissues": [{"tissue": t, "median_tpm": round(v, 3)} for v, t in pairs[:3]],
        "bottom_3_tissues": [{"tissue": t, "median_tpm": round(v, 4)} for v, t in pairs[-3:]],
    }


def fetch_opentargets(ensembl_id: str) -> dict:
    query = """
    query($id: String!) {
      target(ensemblId: $id) {
        id
        approvedSymbol
        tractability { label modality value }
        associatedDiseases(page: { index: 0, size: 3 }) {
          count
          rows {
            score
            disease { id name }
          }
        }
      }
    }
    """
    resp = http_post_json(
        "https://api.platform.opentargets.org/api/v4/graphql",
        {"query": query, "variables": {"id": ensembl_id}},
    )
    t = resp["data"]["target"]
    tract = t.get("tractability") or []
    approved_modalities = sorted(
        {x["modality"] for x in tract if x.get("label") == "Approved Drug" and x.get("value")}
    )
    clinical_modalities = sorted(
        {
            x["modality"]
            for x in tract
            if x.get("label") in {"Approved Drug", "Advanced Clinical", "Phase 1 Clinical"}
            and x.get("value")
        }
    )
    assoc = t["associatedDiseases"]
    return {
        "associated_disease_count": assoc["count"],
        "approved_drug_modalities": approved_modalities,
        "clinical_tractable_modalities": clinical_modalities,
        "top_3_diseases": [
            {
                "id": r["disease"]["id"],
                "name": r["disease"]["name"],
                "score": round(float(r["score"]), 4),
            }
            for r in assoc["rows"]
        ],
    }


def main() -> int:
    print("LIFE-20200 Live Ensembl / GTEx v8 / Open Targets v4 Senescence Baseline Audit")
    print("=" * 86)

    source_paper = fetch_source_paper()
    print(f"Source DOI {SOURCE_DOI}: {source_paper['title']} ({source_paper['published_date']})")
    print("-" * 86)

    genes = []
    for symbol, role, desc in SENESCENCE_PANEL:
        ens = fetch_ensembl(symbol)
        gtex = fetch_gtex_v8(symbol)
        ot = fetch_opentargets(ens["ensembl_id"])
        rec = {
            "symbol": symbol,
            "senescence_role": role,
            "description": desc,
            "ensembl": ens,
            "gtex_v8": gtex,
            "opentargets_v4": ot,
        }
        genes.append(rec)
        print(
            f"{symbol:8s} | {ens['ensembl_id']} | GTEx({gtex['tissue_count']}t): "
            f"max={gtex['max_tpm']:7.2f} ({gtex['max_tissue'][:18]:18s}) "
            f"min={gtex['min_tpm']:6.3f} tau={gtex['yanai_tau_specificity']:.3f} "
            f"CV={gtex['cv_across_tissues']:.2f} | OT_diseases={ot['associated_disease_count']:4d} "
            f"approved={ot['approved_drug_modalities']}"
        )

    taus = [g["gtex_v8"]["yanai_tau_specificity"] for g in genes]
    cvs = [g["gtex_v8"]["cv_across_tissues"] for g in genes]
    folds = [g["gtex_v8"]["max_to_min_fold_range_floored_0p01"] for g in genes]
    diseases = [g["opentargets_v4"]["associated_disease_count"] for g in genes]

    summary = {
        "genes_audited": len(genes),
        "gtex_tissue_count": genes[0]["gtex_v8"]["tissue_count"],
        "yanai_tau_range": [min(taus), max(taus)],
        "cv_across_tissues_range": [min(cvs), max(cvs)],
        "max_to_min_fold_range_across_panel": [min(folds), max(folds)],
        "opentargets_disease_count_range": [min(diseases), max(diseases)],
        "genes_with_tau_ge_0p70": sum(1 for t in taus if t >= 0.70),
        "genes_with_approved_drugs_in_ot": [
            g["symbol"] for g in genes if g["opentargets_v4"]["approved_drug_modalities"]
        ],
        "universal_single_marker_feasible": False,
    }

    report = {
        "problem_id": "LIFE-20200",
        "audit_utc_timestamp": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "source_paper": source_paper,
        "data_sources": [
            "https://api.crossref.org/works/10.22541/au.158022351.12611212",
            "https://rest.ensembl.org/lookup/symbol/homo_sapiens/{symbol}",
            "https://gtexportal.org/api/v2/expression/medianGeneExpression?datasetId=gtex_v8",
            "https://api.platform.opentargets.org/api/v4/graphql",
        ],
        "summary": summary,
        "genes": genes,
    }

    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-audit-life20200-results.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print("-" * 86)
    print(
        f"Across 54 healthy GTEx v8 tissues: Yanai tau = {min(taus):.3f}-{max(taus):.3f}, "
        f"CV = {min(cvs):.2f}-{max(cvs):.2f}, fold range = {min(folds):.1f}x-{max(folds):.1f}x."
    )
    print(
        f"Open Targets v4 disease pleiotropy: {min(diseases)}-{max(diseases)} diseases/gene; "
        f"approved drugs: {summary['genes_with_approved_drugs_in_ot']}."
    )
    print(f"Wrote {out_path}")
    return 0 if len(genes) == len(SENESCENCE_PANEL) else 1


if __name__ == "__main__":
    raise SystemExit(main())
