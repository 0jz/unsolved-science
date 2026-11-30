#!/usr/bin/env python3
"""
Reproducible zero-dependency baseline & anti-loophole spec audit for HLTH-20032:
"The global burden of women's cancers: a grand challenge in global health"
Source paper: Ginsburg et al., The Lancet (2016/2017), doi:10.1016/s0140-6736(16)31392-7.

Queries four live public scientific/health APIs (Python 3.12 stdlib only):
  1. Crossref REST API: live bibliographic metadata for the source Lancet Series paper.
  2. Ensembl REST API: genomic coordinates & Ensembl IDs for six canonical women's
     cancer hereditary/driver genes (BRCA1, BRCA2, TP53, PIK3CA, ERBB2, PALB2).
  3. Open Targets Platform v4 GraphQL API: live disease association scores for those
     six genes in breast/ovarian/cervical oncology, demonstrating mature molecular
     target knowledge vs. unaddressed global-equity implementation gaps.
  4. World Bank Open Data API: live female premature NCD mortality (SH.DYN.NCOM.FE.ZS)
     and current health expenditure per capita (SH.XPD.CHEX.PC.CD) across World (WLD),
     High-Income (HIC), Low- & Middle-Income (LMY), and Low-Income (LIC) strata
     (2015-2023), quantifying the structural HIC-vs-LIC equity gap.

Run:
  python3 submissions/solutions/HLTH-20032/artifacts/jakeybakeypants-baseline-audit-hlth20032.py

Writes jakeybakeypants-baseline-audit-hlth20032-results.json next to this script.
Standard library only (Python 3.12+). Exits 0 iff all live API audits succeed.
"""
from __future__ import annotations

import datetime
import json
import pathlib
import urllib.request
from typing import Any

USER_AGENT = "unsolved-science-hlth20032-spec-audit/1.0"
SOURCE_DOI = "10.1016/s0140-6736(16)31392-7"
GENES = ["BRCA1", "BRCA2", "TP53", "PIK3CA", "ERBB2", "PALB2"]

WB_AGG_MAP = {
    "1W": "WLD",
    "XD": "HIC",
    "XO": "LMY",
    "XM": "LIC",
}


def fetch_json(url: str, data: bytes | None = None, headers: dict[str, str] | None = None) -> Any:
    hdrs = {"User-Agent": USER_AGENT, "Accept": "application/json"}
    if headers:
        hdrs.update(headers)
    req = urllib.request.Request(url, data=data, headers=hdrs)
    with urllib.request.urlopen(req, timeout=30) as resp:
        return json.load(resp)


def fetch_crossref(doi: str) -> dict[str, Any]:
    msg = fetch_json(f"https://api.crossref.org/works/{doi}")["message"]
    year = msg.get("published", {}).get("date-parts", [[None]])[0][0]
    return {
        "doi": doi,
        "url": f"https://doi.org/{doi}",
        "year": year,
        "journal": (msg.get("container-title") or [""])[0],
        "title": (msg.get("title") or [""])[0],
        "is_referenced_by_count": msg.get("is-referenced-by-count"),
    }


def fetch_gene_and_opentargets(symbol: str) -> dict[str, Any]:
    ens = fetch_json(
        f"https://rest.ensembl.org/lookup/symbol/homo_sapiens/{symbol}?content-type=application/json"
    )
    ens_id = ens["id"]
    gql = """
    query($id: String!) {
      target(ensemblId: $id) {
        id
        approvedSymbol
        associatedDiseases(page: {index: 0, size: 10}) {
          rows {
            disease { id name }
            score
          }
        }
      }
    }
    """
    ot = fetch_json(
        "https://api.platform.opentargets.org/api/v4/graphql",
        data=json.dumps({"query": gql, "variables": {"id": ens_id}}).encode("utf-8"),
        headers={"Content-Type": "application/json"},
    )
    rows = ot["data"]["target"]["associatedDiseases"]["rows"]
    womens_hits = [
        {"disease_id": r["disease"]["id"], "disease_name": r["disease"]["name"], "score": round(r["score"], 4)}
        for r in rows
        if any(k in r["disease"]["name"].lower() for k in ("breast", "ovarian", "cervical", "uterine", "endometrial"))
    ]
    top_hit = womens_hits[0] if womens_hits else (
        {"disease_id": rows[0]["disease"]["id"], "disease_name": rows[0]["disease"]["name"], "score": round(rows[0]["score"], 4)}
        if rows else None
    )
    return {
        "symbol": symbol,
        "ensembl_id": ens_id,
        "chromosome": str(ens.get("seq_region_name")),
        "start": ens.get("start"),
        "end": ens.get("end"),
        "top_womens_cancer_association": top_hit,
        "womens_cancer_hits_in_top10": len(womens_hits),
    }


def fetch_wb_indicator(indicator: str) -> dict[str, dict[str, Any]]:
    url = (
        f"https://api.worldbank.org/v2/country/WLD;HIC;LMY;LIC/indicator/{indicator}"
        "?format=json&date=2015:2023&per_page=100"
    )
    raw = fetch_json(url)
    series_by_group: dict[str, dict[int, float]] = {}
    for row in raw[1]:
        if row.get("value") is None:
            continue
        cid = row["country"]["id"]
        label = WB_AGG_MAP.get(cid, cid)
        series_by_group.setdefault(label, {})[int(row["date"])] = round(float(row["value"]), 2)
    out: dict[str, dict[str, Any]] = {}
    for grp, vals in sorted(series_by_group.items()):
        years = sorted(vals)
        out[grp] = {
            "earliest_year": years[0],
            "earliest_value": vals[years[0]],
            "latest_year": years[-1],
            "latest_value": vals[years[-1]],
            "change": round(vals[years[-1]] - vals[years[0]], 2),
        }
    return out


def main() -> int:
    print("=" * 80)
    print("HLTH-20032 SPEC AUDIT · LIVE CROSSREF, ENSEMBL, OPEN TARGETS & WORLD BANK")
    print("=" * 80)

    cr = fetch_crossref(SOURCE_DOI)
    print(f"Source: {cr['title']} ({cr['journal']}, {cr['year']}, Crossref cites={cr['is_referenced_by_count']})")

    print("-" * 80)
    print("CANONICAL WOMEN'S CANCER GENES (ENSEMBL REST + OPEN TARGETS v4)")
    gene_rows: list[dict[str, Any]] = []
    for g in GENES:
        rec = fetch_gene_and_opentargets(g)
        gene_rows.append(rec)
        top = rec["top_womens_cancer_association"]
        print(
            f"  {g:7s} | {rec['ensembl_id']} | chr{rec['chromosome']:2s} | "
            f"top_assoc={top['disease_name']} (score={top['score']:.4f})"
        )

    print("-" * 80)
    print("WORLD BANK GLOBAL HEALTH-EQUITY STRATA (WLD / HIC / LMY / LIC)")
    ncd_fe = fetch_wb_indicator("SH.DYN.NCOM.FE.ZS")
    chex = fetch_wb_indicator("SH.XPD.CHEX.PC.CD")
    for grp in ("HIC", "WLD", "LMY", "LIC"):
        m = ncd_fe[grp]
        e = chex[grp]
        print(
            f"  {grp:3s} | Female prem. NCD mort ({m['latest_year']}): {m['latest_value']:5.2f}% "
            f"(from {m['earliest_value']:5.2f}% in {m['earliest_year']}) | "
            f"Health spend/cap ({e['latest_year']}): ${e['latest_value']:7.2f}"
        )

    mort_ratio = round(ncd_fe["LIC"]["latest_value"] / ncd_fe["HIC"]["latest_value"], 2)
    spend_ratio = round(chex["HIC"]["latest_value"] / chex["LIC"]["latest_value"], 2)
    print(f"Equity gap: LIC/HIC female premature NCD mortality ratio = {mort_ratio}x | HIC/LIC health spending ratio = {spend_ratio}x")

    report = {
        "audit_date_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d"),
        "problem_id": "HLTH-20032",
        "crossref_source": cr,
        "genomic_and_target_evidence": gene_rows,
        "world_bank_equity_baseline": {
            "female_premature_ncd_mortality_pct_SH_DYN_NCOM_FE_ZS": ncd_fe,
            "health_expenditure_per_capita_usd_SH_XPD_CHEX_PC_CD": chex,
            "lic_to_hic_mortality_ratio": mort_ratio,
            "hic_to_lic_expenditure_ratio": spend_ratio,
        },
    }

    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-audit-hlth20032-results.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out_path}")
    return 0 if (len(gene_rows) == len(GENES) and "LIC" in ncd_fe and "HIC" in chex) else 1


if __name__ == "__main__":
    raise SystemExit(main())
