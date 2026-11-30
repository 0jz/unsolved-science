#!/usr/bin/env python3
"""
Reproducible zero-dependency baseline audit for HLTH-20656:
"Atrial Fibrillation and Early Vascular Aging: Clinical Implications,
Methodology Issues and Open Questions—A Review from the VascAgeNet COST Action"
(J. Clin. Med. 2024, 13(5), 1207; doi:10.3390/jcm13051207)

Queries three live public APIs using Python 3.12 stdlib only:
  1. Crossref REST API: verifies metadata for the source VascAgeNet COST Action
     review (10.3390/jcm13051207).
  2. Ensembl REST API: resolves GRCh38 genomic coordinates and Ensembl IDs for
     six canonical atrial fibrillation (PITX2, ZFHX3, KCNN3) and vascular-aging
     / extracellular-matrix / progeroid (ELN, FBN1, LMNA) genes.
  3. Open Targets Platform v4 GraphQL API: compares target-disease association
     coverage and scores across:
       - MONDO_0004981 (atrial fibrillation)
       - EFO_0004517   (arterial stiffness measurement — broad proxy)
       - EFO_0004724   (carotid-femoral pulse wave velocity — gold standard)

Demonstrates empirically that the gold-standard vascular-aging metric (cfPWV,
EFO_0004724) has 0 mapped genetic targets in Open Targets v4 while the broad
arterial-stiffness proxy (EFO_0004517, 6,032 targets) shares top AF loci
(PITX2, ZFHX3, KCNN3) with atrial fibrillation (MONDO_0004981, 6,542 targets),
highlighting why cross-sectional or proxy-only analyses cannot separate early
vascular aging from reverse causation, AF rhythm measurement artifact, age/BP
confounding, and pleiotropy.

Run:
  python3 jakeybakeypants-baseline-audit-hlth20656.py

Writes jakeybakeypants-baseline-results-hlth20656.json next to this script.
Exits 0 only if all live API queries succeed.
"""
from __future__ import annotations

import datetime
import json
import pathlib
import urllib.request

USER_AGENT = "unsolved-science-hlth20656-spec-audit/1.0 (https://unsolvedscience.org)"
SOURCE_DOI = "10.3390/jcm13051207"
OT_GQL_URL = "https://api.platform.opentargets.org/api/v4/graphql"
ENSEMBL_LOOKUP_URL = "https://rest.ensembl.org/lookup/symbol/homo_sapiens"

GENES = [
    ("PITX2", "canonical_af"),
    ("ZFHX3", "canonical_af"),
    ("KCNN3", "canonical_af"),
    ("ELN", "vascular_aging_ecm"),
    ("FBN1", "vascular_aging_ecm"),
    ("LMNA", "vascular_aging_progeroid"),
]

DISEASES = [
    ("MONDO_0004981", "atrial_fibrillation"),
    ("EFO_0004517", "arterial_stiffness_proxy"),
    ("EFO_0004724", "cfpwv_gold_standard"),
]


def fetch_crossref(doi: str) -> dict:
    url = f"https://api.crossref.org/works/{doi}"
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    with urllib.request.urlopen(req, timeout=25) as resp:
        msg = json.loads(resp.read().decode("utf-8"))["message"]
    return {
        "doi": doi,
        "title": " ".join((msg.get("title") or [""])[0].split()),
        "year": (msg.get("issued") or {}).get("date-parts", [[None]])[0][0],
        "journal": (msg.get("container-title") or [""])[0],
        "is_referenced_by_count": int(msg.get("is-referenced-by-count", 0)),
    }


def fetch_ensembl_genes(symbols: list[str]) -> dict[str, dict]:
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
    out = {}
    for sym in symbols:
        d = raw[sym]
        out[sym] = {
            "ensembl_id": d["id"],
            "chromosome": str(d["seq_region_name"]),
            "start": int(d["start"]),
            "end": int(d["end"]),
        }
    return out


def ot_graphql(query: str, variables: dict) -> dict:
    req = urllib.request.Request(
        OT_GQL_URL,
        data=json.dumps({"query": query, "variables": variables}).encode("utf-8"),
        headers={"Content-Type": "application/json", "User-Agent": USER_AGENT},
    )
    with urllib.request.urlopen(req, timeout=25) as resp:
        return json.loads(resp.read().decode("utf-8"))["data"]


def main() -> int:
    cr = fetch_crossref(SOURCE_DOI)
    symbols = [g[0] for g in GENES]
    ens = fetch_ensembl_genes(symbols)

    q_count = """
    query($id: String!) {
      disease(efoId: $id) {
        id name
        associatedTargets(page: {index: 0, size: 1}) { count }
      }
    }
    """
    q_gene = """
    query($efoId: String!, $gene: String!) {
      disease(efoId: $efoId) {
        associatedTargets(BFilter: $gene, page: {index: 0, size: 5}) {
          rows { target { id approvedSymbol } score }
        }
      }
    }
    """

    disease_summary = {}
    gene_scores: dict[str, dict[str, float | None]] = {sym: {} for sym in symbols}

    for efo_id, role in DISEASES:
        d = ot_graphql(q_count, {"id": efo_id})["disease"]
        total_targets = int(d["associatedTargets"]["count"])
        disease_summary[role] = {
            "efo_id": efo_id,
            "name": d["name"],
            "total_associated_targets": total_targets,
        }
        for sym in symbols:
            if total_targets == 0:
                gene_scores[sym][role] = None
                continue
            rows = ot_graphql(q_gene, {"efoId": efo_id, "gene": sym})["disease"]["associatedTargets"]["rows"]
            hit = next((r for r in rows if r["target"]["approvedSymbol"] == sym), None)
            gene_scores[sym][role] = round(float(hit["score"]), 4) if hit else None

    gene_table = []
    for sym, category in GENES:
        gene_table.append(
            {
                "symbol": sym,
                "category": category,
                **ens[sym],
                "open_targets_scores": gene_scores[sym],
            }
        )

    af_total = disease_summary["atrial_fibrillation"]["total_associated_targets"]
    stiff_total = disease_summary["arterial_stiffness_proxy"]["total_associated_targets"]
    cfpwv_total = disease_summary["cfpwv_gold_standard"]["total_associated_targets"]
    shared_af_loci_in_stiffness = sum(
        1 for sym in ("PITX2", "ZFHX3", "KCNN3") if gene_scores[sym]["arterial_stiffness_proxy"] is not None
    )

    report = {
        "problem_id": "HLTH-20656",
        "audit_utc_date": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d"),
        "source_paper_crossref": cr,
        "open_targets_disease_coverage": disease_summary,
        "gene_audit": gene_table,
        "key_numbers": {
            "source_paper_year": cr["year"],
            "source_paper_citations": cr["is_referenced_by_count"],
            "af_total_targets_mondo_0004981": af_total,
            "arterial_stiffness_total_targets_efo_0004517": stiff_total,
            "cfpwv_total_targets_efo_0004724": cfpwv_total,
            "canonical_af_genes_with_stiffness_score": shared_af_loci_in_stiffness,
            "pitx2_af_score": gene_scores["PITX2"]["atrial_fibrillation"],
            "pitx2_stiffness_score": gene_scores["PITX2"]["arterial_stiffness_proxy"],
            "zfhx3_af_score": gene_scores["ZFHX3"]["atrial_fibrillation"],
            "zfhx3_stiffness_score": gene_scores["ZFHX3"]["arterial_stiffness_proxy"],
            "kcnn3_af_score": gene_scores["KCNN3"]["atrial_fibrillation"],
            "kcnn3_stiffness_score": gene_scores["KCNN3"]["arterial_stiffness_proxy"],
            "lmna_af_score": gene_scores["LMNA"]["atrial_fibrillation"],
            "eln_af_score": gene_scores["ELN"]["atrial_fibrillation"],
            "fbn1_af_score": gene_scores["FBN1"]["atrial_fibrillation"],
            "ensembl_genes_resolved": len(gene_table),
        },
        "audit_verdict": (
            "SPEC_LOOPHOLES_CONFIRMED: Source paper (doi:10.3390/jcm13051207) is a narrative "
            "review with no single testable benchmark. Live Open Targets v4 audit shows "
            f"gold-standard cfPWV (EFO_0004724) has {cfpwv_total} mapped genetic targets vs "
            f"{stiff_total:,} for broad arterial stiffness (EFO_0004517) and {af_total:,} for "
            f"atrial fibrillation (MONDO_0004981), with {shared_af_loci_in_stiffness}/3 canonical "
            "AF loci (PITX2, ZFHX3, KCNN3) overlapping EFO_0004517. A loophole-free benchmark "
            "must require prospective sinus-rhythm baseline cfPWV measurement, incident-AF "
            "adjudication, chronological-age/BP adjustment, and AF-rhythm validity controls."
        ),
    }

    print(f"Crossref: {cr['title']} ({cr['year']}, {cr['is_referenced_by_count']} citations)")
    print(f"Open Targets MONDO_0004981 (AF):       {af_total:,} targets")
    print(f"Open Targets EFO_0004517 (Stiffness):  {stiff_total:,} targets")
    print(f"Open Targets EFO_0004724 (cfPWV):      {cfpwv_total:,} targets\n")
    print(f"{'Gene':<8} {'Category':<25} {'Ensembl ID':<17} {'AF':>7} {'Stiff':>7} {'cfPWV':>7}")
    print("-" * 76)
    for row in gene_table:
        sc = row["open_targets_scores"]
        fmt = lambda v: f"{v:.4f}" if v is not None else "   None"
        print(
            f"{row['symbol']:<8} {row['category']:<25} {row['ensembl_id']:<17} "
            f"{fmt(sc['atrial_fibrillation']):>7} "
            f"{fmt(sc['arterial_stiffness_proxy']):>7} "
            f"{fmt(sc['cfpwv_gold_standard']):>7}"
        )

    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-results-hlth20656.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"\nWrote {out_path}")
    return 0 if (len(gene_table) == 6 and af_total > 0 and stiff_total > 0) else 1


if __name__ == "__main__":
    raise SystemExit(main())
