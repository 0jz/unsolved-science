#!/usr/bin/env python3
"""
Baseline multi-database audit for LIFE-20147:
"Grand Challenge in Inflammation" (Front. Immunol. 3:12, 2012,
doi:10.3389/fimmu.2012.00012).

Zero-dependency Python 3.12 script querying live public APIs across six
canonical innate/adaptive inflammation and resolution pathway genes:
  - IL6    (pleiotropic pro-inflammatory / acute-phase cytokine)
  - TNF    (master pro-inflammatory cytokine; host defense vs autoimmunity)
  - IL1B   (inflammasome effector cytokine; sterile inflammation vs infection)
  - NLRP3  (innate inflammasome sensor driving IL-1beta / IL-18 maturation)
  - NFKB1  (master inflammatory/immune transcription factor)
  - IL10   (core anti-inflammatory & inflammation-resolution cytokine)

Live APIs queried:
  1. Crossref REST API (source DOI 10.3389/fimmu.2012.00012)
  2. Ensembl REST API (GRCh38 IDs, coordinates, canonical transcripts)
  3. GTEx Portal API v2 (datasetId=gtex_v8, 54 non-diseased human tissues)
  4. Open Targets Platform v4 GraphQL API (associatedDiseases, tractability,
     and curated safetyLiabilities quantifying host-defense / toxicity risk)

Run:
  /opt/homebrew/bin/python3.12 submissions/solutions/LIFE-20147/artifacts/jakeybakeypants-baseline-audit-life20147.py

Writes jakeybakeypants-baseline-audit-life20147-results.json alongside this script.
Exits 0 only if all 6 genes resolve across Ensembl, GTEx v8, and Open Targets v4.
"""
from __future__ import annotations

import datetime
import json
import pathlib
import statistics
import urllib.request

USER_AGENT = "unsolved-science-life20147-spec-audit/1.0"
SOURCE_DOI = "10.3389/fimmu.2012.00012"

INFLAMMATION_PANEL = [
    ("IL6", "pro_inflammatory_cytokine", "Pleiotropic acute-phase & chronic-inflammation cytokine"),
    ("TNF", "pro_inflammatory_cytokine", "Master pro-inflammatory cytokine; critical for granuloma/TB host defense"),
    ("IL1B", "inflammasome_effector", "Innate alarm cytokine; anti-IL-1beta trades CV benefit vs fatal infection risk"),
    ("NLRP3", "inflammasome_sensor", "Canonical innate inflammasome sensor driving IL-1beta/IL-18 & pyroptosis"),
    ("NFKB1", "master_tf", "Core innate/adaptive immune transcription factor; loss causes immunodeficiency"),
    ("IL10", "resolution_cytokine", "Canonical anti-inflammatory & tissue-resolution cytokine; loss drives colitis"),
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
    max_v, max_t = pairs[0]
    min_v, min_t = pairs[-1]
    mean_v = statistics.mean(vals)
    cv = (statistics.pstdev(vals) / mean_v) if mean_v > 0 else 0.0
    tau = sum(1.0 - (v / max_v) for v in vals) / (len(vals) - 1) if max_v > 0 and len(vals) > 1 else 0.0
    pos_vals = [v for v in vals if v > 0]
    min_pos = min(pos_vals) if pos_vals else 0.0
    fold_range = round(max_v / max(min_pos, 0.01), 1)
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
    }


def fetch_opentargets(ensembl_id: str) -> dict:
    query = """
    query($id: String!) {
      target(ensemblId: $id) {
        id
        approvedSymbol
        tractability { label modality value }
        safetyLiabilities { event }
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
    safety = [s["event"] for s in (t.get("safetyLiabilities") or []) if s.get("event")]
    assoc = t["associatedDiseases"]
    return {
        "associated_disease_count": assoc["count"],
        "approved_drug_modalities": approved_modalities,
        "safety_liability_count": len(safety),
        "sample_safety_liabilities": sorted(set(safety))[:5],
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
    print("LIFE-20147 Live Crossref / Ensembl / GTEx v8 / Open Targets v4 Inflammation Audit")
    print("=" * 88)

    source_paper = fetch_source_paper()
    print(f"Source DOI {SOURCE_DOI}: {source_paper['title']} ({source_paper['published_date']})")
    print("-" * 88)

    genes = []
    for symbol, role, desc in INFLAMMATION_PANEL:
        ens = fetch_ensembl(symbol)
        gtex = fetch_gtex_v8(symbol)
        ot = fetch_opentargets(ens["ensembl_id"])
        rec = {
            "symbol": symbol,
            "pathway_role": role,
            "description": desc,
            "ensembl": ens,
            "gtex_v8": gtex,
            "opentargets_v4": ot,
        }
        genes.append(rec)
        print(
            f"{symbol:6s} | {ens['ensembl_id']} | GTEx({gtex['tissue_count']}t): "
            f"max={gtex['max_tpm']:6.2f} ({gtex['max_tissue'][:16]:16s}) tau={gtex['yanai_tau_specificity']:.3f} "
            f"| OT_dis={ot['associated_disease_count']:4d} safety={ot['safety_liability_count']:2d} "
            f"approved={ot['approved_drug_modalities']}"
        )

    taus = [g["gtex_v8"]["yanai_tau_specificity"] for g in genes]
    diseases = [g["opentargets_v4"]["associated_disease_count"] for g in genes]
    safety_counts = [g["opentargets_v4"]["safety_liability_count"] for g in genes]
    approved_genes = [g["symbol"] for g in genes if g["opentargets_v4"]["approved_drug_modalities"]]

    summary = {
        "genes_audited": len(genes),
        "gtex_tissue_count": genes[0]["gtex_v8"]["tissue_count"],
        "yanai_tau_range": [min(taus), max(taus)],
        "opentargets_disease_count_range": [min(diseases), max(diseases)],
        "total_curated_safety_liabilities": sum(safety_counts),
        "genes_with_curated_safety_liabilities": [
            g["symbol"] for g in genes if g["opentargets_v4"]["safety_liability_count"] > 0
        ],
        "genes_with_approved_drugs": approved_genes,
        "single_cytokine_knockdown_sufficient": False,
    }

    report = {
        "problem_id": "LIFE-20147",
        "audit_utc_timestamp": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "source_paper": source_paper,
        "data_sources": [
            f"https://api.crossref.org/works/{SOURCE_DOI}",
            "https://rest.ensembl.org/lookup/symbol/homo_sapiens/{symbol}",
            "https://gtexportal.org/api/v2/expression/medianGeneExpression?datasetId=gtex_v8",
            "https://api.platform.opentargets.org/api/v4/graphql",
        ],
        "summary": summary,
        "genes": genes,
    }

    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-audit-life20147-results.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print("-" * 88)
    print(
        f"GTEx v8 tau = {min(taus):.3f}-{max(taus):.3f}; Open Targets diseases = {min(diseases)}-{max(diseases)}/gene; "
        f"curated safety liabilities = {sum(safety_counts)} across {summary['genes_with_curated_safety_liabilities']}."
    )
    print(f"Approved drug targets: {approved_genes}. Wrote {out_path}")
    return 0 if len(genes) == len(INFLAMMATION_PANEL) else 1


if __name__ == "__main__":
    raise SystemExit(main())
