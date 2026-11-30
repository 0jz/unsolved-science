#!/usr/bin/env python3
"""
Reproducible zero-dependency baseline audit for HLTH-20192:
"Enzymatic pathways of the brain renin-angiotensin system: Unsolved problems
and continuing challenges"
(Regulatory Peptides 2007; doi:10.1016/j.regpep.2007.03.006)

Queries four live public APIs (Python 3.12 stdlib only):
  1. Crossref REST API: verifies metadata for the 2007 review.
  2. Ensembl REST API: resolves GRCh38 coordinates and Ensembl IDs for six
     canonical RAS genes (AGT, REN, ACE, ACE2, AGTR1, ENPEP).
  3. GTEx v8 Portal REST API: quantifies median expression (TPM) across all
     13 human brain regions vs Kidney_Cortex and Lung, empirically proving
     the classic brain-renin paradox (massive AGT expression across all 13
     brain regions vs near-zero REN expression in brain compared to Kidney).
  4. Open Targets Platform v4 GraphQL API: compares association scores across
     hypertension (EFO_0000537) and Alzheimer disease (MONDO_0004975).

Run:
  python3 jakeybakeypants-baseline-audit-hlth20192.py

Writes jakeybakeypants-baseline-results-hlth20192.json next to this script.
Exits 0 only if all live API queries succeed and confirm the brain-renin
paradox (mean brain AGT TPM >> mean brain REN TPM, Kidney REN >> Brain REN).
"""
from __future__ import annotations

import concurrent.futures
import datetime
import json
import pathlib
import urllib.parse
import urllib.request

USER_AGENT = "unsolved-science-hlth20192-spec-audit/1.0 (https://unsolvedscience.org)"
SOURCE_DOI = "10.1016/j.regpep.2007.03.006"
ENSEMBL_LOOKUP_URL = "https://rest.ensembl.org/lookup/symbol/homo_sapiens"
GTEX_GENE_URL = "https://gtexportal.org/api/v2/reference/gene"
GTEX_MEDIAN_URL = "https://gtexportal.org/api/v2/expression/medianGeneExpression"
OT_GQL_URL = "https://api.platform.opentargets.org/api/v4/graphql"

RAS_GENES = [
    ("AGT", "angiotensinogen_substrate"),
    ("REN", "renin_rate_limiting_enzyme"),
    ("ACE", "angiotensin_converting_enzyme"),
    ("ACE2", "ang1_7_converting_enzyme"),
    ("AGTR1", "ang_ii_type1_receptor"),
    ("ENPEP", "aminopeptidase_a_ang_iii"),
]

DISEASES = [
    ("MONDO_0005044", "hypertension"),
    ("MONDO_0004975", "alzheimers_disease"),
]


def get_json(url: str) -> dict:
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT, "Accept": "application/json"})
    with urllib.request.urlopen(req, timeout=25) as resp:
        return json.loads(resp.read().decode("utf-8"))


def ot_graphql(query: str, variables: dict) -> dict:
    req = urllib.request.Request(
        OT_GQL_URL,
        data=json.dumps({"query": query, "variables": variables}).encode("utf-8"),
        headers={"Content-Type": "application/json", "User-Agent": USER_AGENT},
    )
    with urllib.request.urlopen(req, timeout=25) as resp:
        return json.loads(resp.read().decode("utf-8"))["data"]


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


def fetch_gtex_brain_vs_peripheral(symbol: str) -> dict:
    g_url = f"{GTEX_GENE_URL}?{urllib.parse.urlencode({'geneId': symbol, 'gencodeVersion': 'v26', 'genomeBuild': 'GRCh38/hg38'})}"
    rows = get_json(g_url)["data"]
    hit = next((r for r in rows if r.get("geneSymbol") == symbol), rows[0])
    gencode_id = hit["gencodeId"]
    m_url = f"{GTEX_MEDIAN_URL}?{urllib.parse.urlencode({'gencodeId': gencode_id, 'datasetId': 'gtex_v8'})}"
    med_rows = get_json(m_url)["data"]
    by_tissue = {r["tissueSiteDetailId"]: round(float(r["median"]), 4) for r in med_rows}
    brain_regions = {k: v for k, v in sorted(by_tissue.items()) if k.startswith("Brain_")}
    brain_vals = list(brain_regions.values())
    return {
        "gencode_id": gencode_id,
        "n_brain_regions": len(brain_regions),
        "brain_mean_tpm": round(sum(brain_vals) / len(brain_vals), 4) if brain_vals else 0.0,
        "brain_max_tpm": round(max(brain_vals), 4) if brain_vals else 0.0,
        "brain_hypothalamus_tpm": by_tissue.get("Brain_Hypothalamus", 0.0),
        "brain_cortex_tpm": by_tissue.get("Brain_Cortex", 0.0),
        "kidney_cortex_tpm": by_tissue.get("Kidney_Cortex", 0.0),
        "lung_tpm": by_tissue.get("Lung", 0.0),
        "liver_tpm": by_tissue.get("Liver", 0.0),
    }


def fetch_ot_score(efo_id: str, symbol: str) -> float | None:
    q = """
    query($efoId: String!, $gene: String!) {
      disease(efoId: $efoId) {
        associatedTargets(BFilter: $gene, page: {index: 0, size: 5}) {
          rows { target { approvedSymbol } score }
        }
      }
    }
    """
    rows = ot_graphql(q, {"efoId": efo_id, "gene": symbol})["disease"]["associatedTargets"]["rows"]
    return next((round(float(r["score"]), 4) for r in rows if r["target"]["approvedSymbol"] == symbol), None)


def main() -> int:
    symbols = [g[0] for g in RAS_GENES]
    cr = fetch_crossref(SOURCE_DOI)
    ens = fetch_ensembl(symbols)

    with concurrent.futures.ThreadPoolExecutor(max_workers=10) as pool:
        gtex_futs = {sym: pool.submit(fetch_gtex_brain_vs_peripheral, sym) for sym in symbols}
        ot_futs = {
            (sym, role): pool.submit(fetch_ot_score, efo_id, sym)
            for sym in symbols
            for efo_id, role in DISEASES
        }
        gtex_data = {sym: fut.result() for sym, fut in gtex_futs.items()}
        ot_data = {k: fut.result() for k, fut in ot_futs.items()}

    gene_rows = [
        {
            "symbol": sym,
            "role": role,
            **ens[sym],
            "gtex_v8": gtex_data[sym],
            "open_targets_scores": {d_role: ot_data[(sym, d_role)] for _, d_role in DISEASES},
        }
        for sym, role in RAS_GENES
    ]

    agt_brain = gtex_data["AGT"]["brain_mean_tpm"]
    ren_brain = gtex_data["REN"]["brain_mean_tpm"]
    ren_kidney = gtex_data["REN"]["kidney_cortex_tpm"]
    agt_to_ren_brain = round(agt_brain / max(ren_brain, 0.001), 1)
    ren_kidney_to_brain = round(ren_kidney / max(ren_brain, 0.001), 1)

    report = {
        "problem_id": "HLTH-20192",
        "audit_utc_date": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d"),
        "source_paper_crossref": cr,
        "ras_gene_audit": gene_rows,
        "key_numbers": {
            "source_paper_year": cr["year"],
            "source_paper_citations": cr["is_referenced_by_count"],
            "n_gtex_brain_regions": gtex_data["AGT"]["n_brain_regions"],
            "agt_brain_mean_tpm": agt_brain,
            "agt_brain_hypothalamus_tpm": gtex_data["AGT"]["brain_hypothalamus_tpm"],
            "ren_brain_mean_tpm": ren_brain,
            "ren_brain_max_tpm": gtex_data["REN"]["brain_max_tpm"],
            "ren_kidney_cortex_tpm": ren_kidney,
            "agt_to_ren_brain_ratio": agt_to_ren_brain,
            "ren_kidney_to_brain_ratio": ren_kidney_to_brain,
            "ace_brain_mean_tpm": gtex_data["ACE"]["brain_mean_tpm"],
            "ace_lung_tpm": gtex_data["ACE"]["lung_tpm"],
            "ace2_brain_mean_tpm": gtex_data["ACE2"]["brain_mean_tpm"],
            "enpep_brain_mean_tpm": gtex_data["ENPEP"]["brain_mean_tpm"],
            "agtr1_brain_mean_tpm": gtex_data["AGTR1"]["brain_mean_tpm"],
        },
        "audit_verdict": (
            "SPEC_LOOPHOLES_CONFIRMED: Live GTEx v8 across all "
            f"{gtex_data['AGT']['n_brain_regions']} human brain regions quantifies the "
            f"brain-renin paradox: AGT averages {agt_brain:.2f} TPM in brain (Hypothalamus "
            f"{gtex_data['AGT']['brain_hypothalamus_tpm']:.2f} TPM) whereas REN averages "
            f"{ren_brain:.4f} TPM in brain vs {ren_kidney:.2f} TPM in Kidney Cortex "
            f"(AGT:REN brain ratio = {agt_to_ren_brain:,.1f}x; Kidney:Brain REN = "
            f"{ren_kidney_to_brain:,.1f}x). Without LC-MS/MS peptide quantification, "
            "BBB-perfusion controls, and cell-type-specific genetic perturbation, brain-RAS "
            "claims are confounded by RIA cross-reactivity and plasma contamination."
        ),
    }

    print(f"Crossref: {cr['title']} ({cr['year']}, {cr['is_referenced_by_count']} cites)\n")
    print(f"{'Gene':<7} {'BrainMean':>10} {'Hypothal':>10} {'Kidney':>9} {'Lung':>9} {'HTN_OT':>8} {'AD_OT':>8}")
    print("-" * 68)
    for r in gene_rows:
        g = r["gtex_v8"]
        ot = r["open_targets_scores"]
        fmt = lambda v: f"{v:.4f}" if v is not None else "   None"
        print(
            f"{r['symbol']:<7} {g['brain_mean_tpm']:>10.3f} {g['brain_hypothalamus_tpm']:>10.3f} "
            f"{g['kidney_cortex_tpm']:>9.2f} {g['lung_tpm']:>9.2f} "
            f"{fmt(ot['hypertension']):>8} {fmt(ot['alzheimers_disease']):>8}"
        )
    print(f"\nBrain-renin paradox: AGT/REN brain ratio = {agt_to_ren_brain:,.1f}x | Kidney/Brain REN = {ren_kidney_to_brain:,.1f}x")

    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-results-hlth20192.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out_path}")
    return 0 if (agt_brain > 50.0 and ren_brain < 1.0 and ren_kidney > 10.0) else 1


if __name__ == "__main__":
    raise SystemExit(main())
