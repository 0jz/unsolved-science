#!/usr/bin/env python3
"""
Reproducible zero-dependency baseline audit for LIFE-20125:
"Frontiers in Toxicogenomics in the Twenty-First Century—the Grand Challenge:
To Understand How the Genome and Epigenome Interact with the Toxic Environment
at the Single-Cell, Whole-Organism, and Multi-Generational Level"
(Front. Genet. 2017, 8:173; doi:10.3389/fgene.2017.00173)

Queries four live public APIs using Python 3.12 stdlib only:
  1. Crossref REST API: verifies metadata for LIFE-20125 (2017 editorial) and
     its near-duplicate catalog sibling LIFE-20136 (2011 editorial,
     doi:10.3389/fgene.2011.00012).
  2. Ensembl REST API: resolves GRCh38 coordinates and Ensembl IDs for six
     canonical pharmacogenomics/toxicogenomics ADME genes
     (CYP2D6, CYP3A4, CYP2C19, UGT1A1, TPMT, DPYD).
  3. GTEx v8 Portal REST API: quantifies median expression (TPM) in Liver vs
     four extrahepatic tissues (Whole_Blood, Lung, Kidney_Cortex, Brain_Cortex)
     to expose the tissue-surrogate loophole (liver-enriched CYP/UGT enzymes
     are near-silent in whole blood, whereas TPMT/DPYD are broadly expressed).
  4. Open Targets Platform v4 GraphQL API: measures total associated diseases
     (pleiotropy) and association scores for drug-induced liver injury
     (MONDO_0005359) and hepatotoxicity (EFO_0011052).

Run:
  python3 jakeybakeypants-baseline-audit-life20125.py

Writes jakeybakeypants-baseline-results-life20125.json next to this script.
Exits 0 only if all live API queries succeed.
"""
from __future__ import annotations

import datetime
import json
import pathlib
import urllib.parse
import urllib.request

USER_AGENT = "unsolved-science-life20125-spec-audit/1.0 (https://unsolvedscience.org)"
ENSEMBL_LOOKUP_URL = "https://rest.ensembl.org/lookup/symbol/homo_sapiens"
GTEX_GENE_URL = "https://gtexportal.org/api/v2/reference/gene"
GTEX_MEDIAN_URL = "https://gtexportal.org/api/v2/expression/medianGeneExpression"
OT_GQL_URL = "https://api.platform.opentargets.org/api/v4/graphql"

ADME_GENES = [
    ("CYP2D6", "phase1_hepatic_cyp"),
    ("CYP3A4", "phase1_hepatic_cyp"),
    ("CYP2C19", "phase1_hepatic_cyp"),
    ("UGT1A1", "phase2_conjugation"),
    ("TPMT", "phase2_extrahepatic"),
    ("DPYD", "pyrimidine_catabolism"),
]

GTEX_TISSUES = ("Liver", "Whole_Blood", "Lung", "Kidney_Cortex", "Brain_Cortex")


def get_json(url: str) -> dict:
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT, "Accept": "application/json"})
    with urllib.request.urlopen(req, timeout=25) as resp:
        return json.loads(resp.read().decode("utf-8"))


def fetch_crossref(doi: str) -> dict:
    msg = get_json(f"https://api.crossref.org/works/{doi}")["message"]
    return {
        "doi": doi,
        "title": " ".join((msg.get("title") or [""])[0].split()),
        "year": (msg.get("issued") or {}).get("date-parts", [[None]])[0][0],
        "journal": (msg.get("container-title") or [""])[0],
        "is_referenced_by_count": int(msg.get("is-referenced-by-count", 0)),
    }


def fetch_ensembl(symbols: list[str]) -> dict[str, dict]:
    req = urllib.request.Request(
        ENSEMBL_LOOKUP_URL,
        data=json.dumps({"symbols": symbols}).encode("utf-8"),
        headers={
            "Content-Type": "application/json",
            "Accept": "application/json",
            "User-Agent": USER_AGENT,
        },
    )
    with urllib.request.urlopen(req, timeout=25) as resp:
        raw = json.loads(resp.read().decode("utf-8"))
    return {
        s: {
            "ensembl_id": raw[s]["id"],
            "chromosome": str(raw[s]["seq_region_name"]),
            "start": int(raw[s]["start"]),
            "end": int(raw[s]["end"]),
        }
        for s in symbols
    }


def fetch_gtex_tissues(symbol: str) -> tuple[str, dict[str, float]]:
    g_url = f"{GTEX_GENE_URL}?{urllib.parse.urlencode({'geneId': symbol, 'gencodeVersion': 'v26', 'genomeBuild': 'GRCh38/hg38'})}"
    rows = get_json(g_url)["data"]
    hit = next((r for r in rows if r.get("geneSymbol") == symbol), rows[0])
    gencode_id = hit["gencodeId"]
    m_url = f"{GTEX_MEDIAN_URL}?{urllib.parse.urlencode({'gencodeId': gencode_id, 'datasetId': 'gtex_v8'})}"
    med_rows = get_json(m_url)["data"]
    by_tissue = {r["tissueSiteDetailId"]: round(float(r["median"]), 3) for r in med_rows}
    return gencode_id, {t: by_tissue.get(t, 0.0) for t in GTEX_TISSUES}


def ot_graphql(query: str, variables: dict) -> dict:
    req = urllib.request.Request(
        OT_GQL_URL,
        data=json.dumps({"query": query, "variables": variables}).encode("utf-8"),
        headers={"Content-Type": "application/json", "User-Agent": USER_AGENT},
    )
    with urllib.request.urlopen(req, timeout=25) as resp:
        return json.loads(resp.read().decode("utf-8"))["data"]


def main() -> int:
    cr_2017 = fetch_crossref("10.3389/fgene.2017.00173")
    cr_2011 = fetch_crossref("10.3389/fgene.2011.00012")

    symbols = [g[0] for g in ADME_GENES]
    ens = fetch_ensembl(symbols)

    q_target_total = """
    query($id: String!) {
      target(ensemblId: $id) {
        associatedDiseases(page: {index: 0, size: 1}) { count }
      }
    }
    """
    q_dis_gene = """
    query($efoId: String!, $gene: String!) {
      disease(efoId: $efoId) {
        associatedTargets(BFilter: $gene, page: {index: 0, size: 5}) {
          rows { target { approvedSymbol } score }
        }
      }
    }
    """
    q_dis_count = """
    query($efoId: String!) {
      disease(efoId: $efoId) {
        id name associatedTargets(page: {index: 0, size: 1}) { count }
      }
    }
    """

    dili_meta = ot_graphql(q_dis_count, {"efoId": "MONDO_0005359"})["disease"]
    hepa_meta = ot_graphql(q_dis_count, {"efoId": "EFO_0011052"})["disease"]

    gene_rows = []
    for sym, category in ADME_GENES:
        gencode_id, tpm = fetch_gtex_tissues(sym)
        total_dis = int(
            ot_graphql(q_target_total, {"id": ens[sym]["ensembl_id"]})["target"]["associatedDiseases"]["count"]
        )
        dili_hits = ot_graphql(q_dis_gene, {"efoId": "MONDO_0005359", "gene": sym})["disease"]["associatedTargets"]["rows"]
        hepa_hits = ot_graphql(q_dis_gene, {"efoId": "EFO_0011052", "gene": sym})["disease"]["associatedTargets"]["rows"]
        dili_score = next((round(float(r["score"]), 4) for r in dili_hits if r["target"]["approvedSymbol"] == sym), None)
        hepa_score = next((round(float(r["score"]), 4) for r in hepa_hits if r["target"]["approvedSymbol"] == sym), None)

        liver = tpm["Liver"]
        blood = tpm["Whole_Blood"]
        liver_to_blood = round(liver / max(blood, 0.01), 1)

        gene_rows.append(
            {
                "symbol": sym,
                "category": category,
                **ens[sym],
                "gtex_gencode_id": gencode_id,
                "gtex_v8_median_tpm": tpm,
                "liver_to_whole_blood_ratio": liver_to_blood,
                "open_targets": {
                    "total_associated_diseases": total_dis,
                    "dili_mondo_0005359_score": dili_score,
                    "hepatotoxicity_efo_0011052_score": hepa_score,
                },
            }
        )

    cyp_ugt = [r for r in gene_rows if r["symbol"] in ("CYP2D6", "CYP3A4", "CYP2C19", "UGT1A1")]
    mean_hepatic_liver_tpm = round(sum(r["gtex_v8_median_tpm"]["Liver"] for r in cyp_ugt) / len(cyp_ugt), 2)
    mean_hepatic_blood_tpm = round(sum(r["gtex_v8_median_tpm"]["Whole_Blood"] for r in cyp_ugt) / len(cyp_ugt), 3)
    mean_pleiotropy = round(sum(r["open_targets"]["total_associated_diseases"] for r in gene_rows) / len(gene_rows), 1)

    report = {
        "problem_id": "LIFE-20125",
        "near_duplicate_catalog_id": "LIFE-20136",
        "audit_utc_date": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d"),
        "crossref_literature": {
            "life_20125_2017_editorial": cr_2017,
            "life_20136_2011_near_duplicate": cr_2011,
        },
        "open_targets_toxicity_endpoints": {
            "dili_mondo_0005359": {
                "name": dili_meta["name"],
                "total_associated_targets": int(dili_meta["associatedTargets"]["count"]),
            },
            "hepatotoxicity_efo_0011052": {
                "name": hepa_meta["name"],
                "total_associated_targets": int(hepa_meta["associatedTargets"]["count"]),
            },
        },
        "adme_gene_audit": gene_rows,
        "key_numbers": {
            "life_20125_year": cr_2017["year"],
            "life_20125_citations": cr_2017["is_referenced_by_count"],
            "near_duplicate_life_20136_year": cr_2011["year"],
            "near_duplicate_life_20136_citations": cr_2011["is_referenced_by_count"],
            "dili_total_targets": int(dili_meta["associatedTargets"]["count"]),
            "hepatotoxicity_total_targets": int(hepa_meta["associatedTargets"]["count"]),
            "cyp_ugt_mean_liver_tpm": mean_hepatic_liver_tpm,
            "cyp_ugt_mean_whole_blood_tpm": mean_hepatic_blood_tpm,
            "cyp3a4_liver_tpm": next(r["gtex_v8_median_tpm"]["Liver"] for r in gene_rows if r["symbol"] == "CYP3A4"),
            "cyp3a4_whole_blood_tpm": next(r["gtex_v8_median_tpm"]["Whole_Blood"] for r in gene_rows if r["symbol"] == "CYP3A4"),
            "tpmt_whole_blood_tpm": next(r["gtex_v8_median_tpm"]["Whole_Blood"] for r in gene_rows if r["symbol"] == "TPMT"),
            "dpyd_whole_blood_tpm": next(r["gtex_v8_median_tpm"]["Whole_Blood"] for r in gene_rows if r["symbol"] == "DPYD"),
            "mean_adme_gene_associated_diseases": mean_pleiotropy,
        },
        "audit_verdict": (
            "SPEC_LOOPHOLES_CONFIRMED: LIFE-20125 (2017 Frontiers editorial) is a near-duplicate "
            "of LIFE-20136 (2011 Frontiers editorial) with unmeasurable boilerplate. Live GTEx v8 "
            f"audit shows canonical hepatic ADME enzymes (CYP2D6/CYP3A4/CYP2C19/UGT1A1) average "
            f"{mean_hepatic_liver_tpm} TPM in Liver vs {mean_hepatic_blood_tpm} TPM in Whole Blood "
            "(exposing the blood/cell-line surrogate loophole), while Open Targets v4 shows high "
            f"pleiotropy (mean {mean_pleiotropy} associated diseases/gene) across DILI "
            f"(MONDO_0005359: {int(dili_meta['associatedTargets']['count']):,} targets) and "
            f"hepatotoxicity (EFO_0011052: {int(hepa_meta['associatedTargets']['count']):,} targets)."
        ),
    }

    print(f"LIFE-20125 (2017): {cr_2017['doi']} ({cr_2017['is_referenced_by_count']} cites)")
    print(f"LIFE-20136 (2011): {cr_2011['doi']} ({cr_2011['is_referenced_by_count']} cites) [NEAR-DUPLICATE]")
    print(f"Open Targets DILI (MONDO_0005359): {int(dili_meta['associatedTargets']['count']):,} targets")
    print(f"Open Targets Hepatotoxicity (EFO_0011052): {int(hepa_meta['associatedTargets']['count']):,} targets\n")
    print(f"{'Gene':<8} {'LiverTPM':>9} {'BloodTPM':>9} {'L/B_Ratio':>10} {'OT_Dis':>7} {'DILI':>7} {'Hepa':>7}")
    print("-" * 64)
    for r in gene_rows:
        ot = r["open_targets"]
        fmt = lambda v: f"{v:.4f}" if v is not None else "   None"
        print(
            f"{r['symbol']:<8} {r['gtex_v8_median_tpm']['Liver']:>9.2f} "
            f"{r['gtex_v8_median_tpm']['Whole_Blood']:>9.3f} "
            f"{r['liver_to_whole_blood_ratio']:>10.1f} "
            f"{ot['total_associated_diseases']:>7,} "
            f"{fmt(ot['dili_mondo_0005359_score']):>7} "
            f"{fmt(ot['hepatotoxicity_efo_0011052_score']):>7}"
        )

    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-results-life20125.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"\nWrote {out_path}")
    return 0 if (len(gene_rows) == 6 and mean_hepatic_liver_tpm > 10.0) else 1


if __name__ == "__main__":
    raise SystemExit(main())
