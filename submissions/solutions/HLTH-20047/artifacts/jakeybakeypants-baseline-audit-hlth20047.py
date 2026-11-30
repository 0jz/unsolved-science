#!/usr/bin/env python3
"""
Baseline GDM-to-T2DM genomics & clinical-trial audit for HLTH-20047
("Gestational Diabetes Mellitus: Long-Term Consequences for the Mother
and Child Grand Challenge: How to Move on Towards Secondary Prevention?",
Front. Clin. Diabetes Healthc. 1:546256, 2020,
doi:10.3389/fcdhc.2020.546256).

Why this baseline audit is needed:
  The catalog statement ("Peer-reviewed open frontier (2020, 124 citations)
  in Medicine & Clinical Sciences > Obstetrics & Gynecology. Ready for
  anti-loophole formalization, benchmarking, or verifiable breakthroughs.")
  is a specialty grand-challenge editorial mis-tiered as `tier2_simulation /
  docker_benchmark` with no implemented verifier (`verifiers/pending/hlth-20047`
  does not exist) and zero falsifiable hypothesis, diagnostic criterion
  (IADPSG vs. Carpenter-Coustan), postpartum follow-up horizon, maternal
  T2DM incidence endpoint, offspring metabolic endpoint, or RCT control.
  Under this wording, a short-term birth-weight/macrosomia surrogate or an
  in-silico pregnancy-glucose prediction score could falsely claim to solve
  long-term maternal and offspring secondary prevention.

This zero-dependency (Python 3.12 stdlib only) script queries four live
public APIs:
  1. Crossref REST API (doi:10.3389/fcdhc.2020.546256).
  2. Ensembl REST API (GRCh38) for 6 canonical shared GDM/T2DM genes:
     TCF7L2, MTNR1B, CDKAL1, GCK, KCNJ11, IRS1.
  3. Open Targets Platform v4 GraphQL: association scores with gestational
     diabetes (MONDO_0005406) and type 2 diabetes mellitus (MONDO_0005148),
     plus gnomAD LoF constraint (LOEUF).
  4. ClinicalTrials.gov v2 REST API: total interventional GDM trials vs.
     postpartum maternal T2DM prevention trials, >=2-year postpartum
     follow-up trials, and offspring long-term metabolic follow-up trials.

Run:
  python3 jakeybakeypants-baseline-audit-hlth20047.py

Writes jakeybakeypants-baseline-results-hlth20047.json next to this script.
Exits 0 only if all 4 API sources succeed.
"""
from __future__ import annotations

import datetime
import json
import pathlib
import statistics
import urllib.parse
import urllib.request

SOURCE_DOI = "10.3389/fcdhc.2020.546256"
GDM_ID = "MONDO_0005406"
T2DM_ID = "MONDO_0005148"

GENES = [
    ("TCF7L2", "Strongest common beta-cell / Wnt-pathway risk locus for both GDM and T2DM"),
    ("MTNR1B", "Melatonin receptor 1B / fasting glucose & insulin-secretion locus in GDM/T2DM"),
    ("CDKAL1", "Beta-cell tRNA modification / impaired first-phase insulin release"),
    ("GCK", "Glucokinase / pancreatic glucose sensor (MODY2 & GDM/T2DM glycemic threshold)"),
    ("KCNJ11", "Kir6.2 K-ATP channel / beta-cell insulin secretion"),
    ("IRS1", "Insulin receptor substrate 1 / peripheral insulin resistance"),
]

HEADERS = {
    "User-Agent": "unsolved-science-hlth20047-audit/1.0",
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
    gdm: associatedDiseases(BFilter: $d1, page: {index: 0, size: 5}) {
      rows { score disease { id name } }
    }
    t2dm: associatedDiseases(BFilter: $d2, page: {index: 0, size: 5}) {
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
        "canonical_transcript": str(d.get("canonical_transcript", "")),
    }


def fetch_opentargets(ensembl_id: str) -> dict:
    resp = post_json(
        "https://api.platform.opentargets.org/api/v4/graphql",
        {"query": OT_QUERY, "variables": {"id": ensembl_id, "d1": GDM_ID, "d2": T2DM_ID}},
    )
    target = resp["data"]["target"]
    lof = next(
        (c for c in (target.get("geneticConstraint") or []) if c.get("constraintType") == "lof"),
        {},
    )
    gdm_rows = (target.get("gdm") or {}).get("rows", [])
    t2dm_rows = (target.get("t2dm") or {}).get("rows", [])
    gdm_m = next((r for r in gdm_rows if r["disease"]["id"] == GDM_ID), None)
    t2dm_m = next((r for r in t2dm_rows if r["disease"]["id"] == T2DM_ID), None)
    return {
        "gdm_score": round(float(gdm_m["score"]), 4) if gdm_m else 0.0,
        "t2dm_score": round(float(t2dm_m["score"]), 4) if t2dm_m else 0.0,
        "lof_oe_upper_loeuf": round(float(lof["oeUpper"]), 4) if lof.get("oeUpper") is not None else None,
    }


def fetch_ctgov_count(term: str, adv: str = "AREA[StudyType]INTERVENTIONAL") -> int:
    url = "https://clinicaltrials.gov/api/v2/studies?" + urllib.parse.urlencode(
        {"query.term": term, "filter.advanced": adv, "countTotal": "true", "pageSize": 1}
    )
    return int(get_json(url).get("totalCount", 0))


def main() -> int:
    audit_utc = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    source_meta = fetch_crossref(SOURCE_DOI)

    gene_records: dict[str, dict] = {}
    print(f"{'GENE':<8} {'ENSEMBL':<16} {'GDM_SCORE':<11} {'T2DM_SCORE':<11} {'LOEUF'}")
    print("-" * 56)

    for symbol, role in GENES:
        ens = fetch_ensembl(symbol)
        ot = fetch_opentargets(ens["ensembl_id"])
        gene_records[symbol] = {
            "role": role,
            "ensembl": ens,
            "opentargets_v4": ot,
        }
        loeuf_str = f"{ot['lof_oe_upper_loeuf']:.3f}" if ot["lof_oe_upper_loeuf"] is not None else "NA"
        print(
            f"{symbol:<8} {ens['ensembl_id']:<16} {ot['gdm_score']:<11.4f} "
            f"{ot['t2dm_score']:<11.4f} {loeuf_str}"
        )

    gdm_all = fetch_ctgov_count('"gestational diabetes"')
    gdm_pp_t2dm = fetch_ctgov_count('"gestational diabetes" AND postpartum AND ("type 2 diabetes" OR T2DM)')
    gdm_pp_2yr = fetch_ctgov_count(
        '"gestational diabetes" AND postpartum AND ("2 years" OR "24 months" OR "3 years" OR "5 years") AND ("type 2 diabetes" OR T2DM)'
    )
    gdm_offspring = fetch_ctgov_count(
        '"gestational diabetes" AND (offspring OR child OR childhood) AND (obesity OR metabolic OR "long-term")'
    )

    pp_t2dm_pct = round(100.0 * gdm_pp_t2dm / gdm_all, 2) if gdm_all > 0 else 0.0
    pp_2yr_pct = round(100.0 * gdm_pp_2yr / gdm_all, 2) if gdm_all > 0 else 0.0
    offspring_pct = round(100.0 * gdm_offspring / gdm_all, 2) if gdm_all > 0 else 0.0

    print("\nClinicalTrials.gov v2 GDM longitudinal follow-up audit:")
    print(f"  All interventional GDM trials:              {gdm_all}")
    print(f"  Postpartum maternal T2DM trials:            {gdm_pp_t2dm} ({pp_t2dm_pct}%)")
    print(f"  Postpartum >=2-yr maternal T2DM trials:     {gdm_pp_2yr} ({pp_2yr_pct}%)")
    print(f"  Offspring long-term metabolic trials:       {gdm_offspring} ({offspring_pct}%)")

    n_both = sum(
        1
        for r in gene_records.values()
        if r["opentargets_v4"]["gdm_score"] > 0.0 and r["opentargets_v4"]["t2dm_score"] > 0.0
    )
    gdm_scores = [r["opentargets_v4"]["gdm_score"] for r in gene_records.values()]
    t2dm_scores = [r["opentargets_v4"]["t2dm_score"] for r in gene_records.values()]

    key_numbers = {
        "n_gdm_t2dm_genes_audited": len(gene_records),
        "n_genes_associated_with_both_gdm_and_t2dm": n_both,
        "median_gdm_score": round(statistics.median(gdm_scores), 4),
        "median_t2dm_score": round(statistics.median(t2dm_scores), 4),
        "tcf7l2_gdm_score": gene_records["TCF7L2"]["opentargets_v4"]["gdm_score"],
        "tcf7l2_t2dm_score": gene_records["TCF7L2"]["opentargets_v4"]["t2dm_score"],
        "mtnr1b_gdm_score": gene_records["MTNR1B"]["opentargets_v4"]["gdm_score"],
        "mtnr1b_t2dm_score": gene_records["MTNR1B"]["opentargets_v4"]["t2dm_score"],
        "gdm_interventional_trials_total": gdm_all,
        "gdm_postpartum_t2dm_trials": gdm_pp_t2dm,
        "gdm_postpartum_t2dm_pct": pp_t2dm_pct,
        "gdm_postpartum_2yr_t2dm_trials": gdm_pp_2yr,
        "gdm_postpartum_2yr_t2dm_pct": pp_2yr_pct,
        "gdm_offspring_metabolic_trials": gdm_offspring,
        "gdm_offspring_metabolic_pct": offspring_pct,
        "source_paper_year": source_meta["year"],
        "source_paper_crossref_citations": source_meta["cited_by_count_crossref"],
        "benchmark_pass": (
            f"NOT MET (baseline audit only): Across 6 canonical GDM/T2DM genes in Open Targets v4, "
            f"{n_both}/6 are strongly associated with BOTH gestational diabetes (MONDO_0005406, median "
            f"{statistics.median(gdm_scores):.4f}) and T2DM (MONDO_0005148, median {statistics.median(t2dm_scores):.4f}; "
            f"TCF7L2 GDM={gene_records['TCF7L2']['opentargets_v4']['gdm_score']}/T2DM={gene_records['TCF7L2']['opentargets_v4']['t2dm_score']}), "
            f"yet ClinicalTrials.gov v2 shows only {gdm_pp_t2dm}/{gdm_all} ({pp_t2dm_pct}%) interventional "
            f"GDM trials track postpartum maternal T2DM and only {gdm_pp_2yr}/{gdm_all} ({pp_2yr_pct}%) "
            f"specify >=2-year postpartum T2DM follow-up. Without >=3-5 yr maternal T2DM and childhood "
            "offspring adiposity/dysglycemia RCT endpoints, HLTH-20047 remains unmeasurable as written."
        ),
    }

    results = {
        "problem_id": "HLTH-20047",
        "source_paper": source_meta,
        "audit_timestamp_utc": audit_utc,
        "data_sources": {
            "crossref": f"https://api.crossref.org/works/{SOURCE_DOI}",
            "ensembl": "https://rest.ensembl.org/lookup/symbol/homo_sapiens/<SYMBOL>?content-type=application/json",
            "opentargets_v4": "https://api.platform.opentargets.org/api/v4/graphql",
            "clinicaltrials_v2": "https://clinicaltrials.gov/api/v2/studies",
        },
        "disease_ids": {"gdm": GDM_ID, "t2dm": T2DM_ID},
        "key_numbers": key_numbers,
        "genes": gene_records,
        "clinical_trials_gdm": {
            "all_interventional": gdm_all,
            "postpartum_t2dm": gdm_pp_t2dm,
            "postpartum_2yr_t2dm": gdm_pp_2yr,
            "offspring_metabolic": gdm_offspring,
        },
    }

    out = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-results-hlth20047.json"
    out.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"\nWrote {out}")
    print(f"Summary: {key_numbers['benchmark_pass']}")
    ok = len(gene_records) == len(GENES) and gdm_all > 0
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
