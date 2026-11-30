#!/usr/bin/env python3
"""
Baseline multi-database audit for HLTH-20145:
"The Grand Challenge - Managing End-Staged Joint Osteoarthritis"
(Front. Surg. 1:9, 2014, doi:10.3389/fsurg.2014.00009).

Zero-dependency Python 3.12 script querying live public APIs:
  1. Crossref REST API:
       - Source paper (10.3389/fsurg.2014.00009)
       - Hochberg et al. (2019, JAMA, 10.1001/jama.2019.14735): FORWARD
         sprifermin trial showing MRI cartilage-thickness gain WITHOUT WOMAC
         pain improvement (structure-symptom discordance)
       - Schnitzer et al. (2019, JAMA, 10.1001/jama.2019.8044): tanezumab
         anti-NGF trial showing pain reduction WITH rapidly progressive OA
         (RPOA) and total joint replacement safety signal
  2. Ensembl REST API + Open Targets Platform v4 GraphQL across six canonical
     OA cartilage/DMOAD/pain targets: GDF5, COL2A1, MMP13, ADAMTS5, IL1B, NGF
  3. ClinicalTrials.gov REST API v2 across Phase II/III OA DMOAD & anti-NGF
     trials, classifying primary outcomes into structure-only, symptom-only,
     vs co-primary (both structural and symptom/joint-survival).

Run:
  /opt/homebrew/bin/python3.12 submissions/solutions/HLTH-20145/artifacts/jakeybakeypants-baseline-audit-hlth20145.py

Writes jakeybakeypants-baseline-audit-hlth20145-results.json alongside this script.
Exits 0 only if Crossref, Ensembl, Open Targets v4, and ClinicalTrials.gov v2
all resolve live.
"""
from __future__ import annotations

import datetime
import json
import pathlib
import urllib.parse
import urllib.request

USER_AGENT = "unsolved-science-hlth20145-spec-audit/1.0"

DOIS = [
    ("Source_Front_Surg_2014", "10.3389/fsurg.2014.00009"),
    ("Hochberg_2019_JAMA_Sprifermin", "10.1001/jama.2019.14735"),
    ("Schnitzer_2019_JAMA_Tanezumab", "10.1001/jama.2019.8044"),
]

OA_TARGETS = [
    ("GDF5", "cartilage_anabolism", "Growth differentiation factor 5; top GWAS OA susceptibility locus"),
    ("COL2A1", "cartilage_matrix", "Type II collagen alpha-1; primary articular cartilage structural matrix"),
    ("MMP13", "matrix_degradation", "Collagenase-3; primary type II collagen-degrading metalloproteinase"),
    ("ADAMTS5", "aggrecan_degradation", "Aggrecanase-2; primary aggrecan-cleaving enzyme in OA cartilage"),
    ("IL1B", "synovial_inflammation", "Pro-inflammatory cytokine driving catabolic synovitis in OA"),
    ("NGF", "nociceptive_pain", "Nerve growth factor; anti-NGF relieves pain but triggers RPOA/TJR"),
]

SYMPTOM_KW = ("womac", "pain", "koos", "hoos", "nrs", "vas", "function", "pga", "symptom")
STRUCT_KW = ("cartilage", "jsw", "joint space", "mri", "radiograph", "kellgren", "arthroplasty", "replacement", "tkr", "tjr", "rpoa", "thickness", "volume")


def http_get_json(url: str) -> dict | list:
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


def fetch_crossref(doi: str) -> dict:
    msg = http_get_json(f"https://api.crossref.org/works/{doi}")["message"]
    pub = msg.get("published") or msg.get("issued") or {}
    year = (pub.get("date-parts") or [[None]])[0][0]
    return {
        "doi": doi,
        "url": f"https://doi.org/{doi}",
        "title": (msg.get("title") or [""])[0],
        "year": year,
        "citation_count_crossref": msg.get("is-referenced-by-count"),
    }


def fetch_ensembl(symbol: str) -> dict:
    d = http_get_json(
        f"https://rest.ensembl.org/lookup/symbol/homo_sapiens/{symbol}?content-type=application/json"
    )
    return {
        "ensembl_id": d["id"],
        "chromosome": d.get("seq_region_name"),
        "start": d.get("start"),
        "end": d.get("end"),
        "canonical_transcript": d.get("canonical_transcript"),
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
          rows { score disease { id name } }
        }
      }
    }
    """
    t = http_post_json(
        "https://api.platform.opentargets.org/api/v4/graphql",
        {"query": query, "variables": {"id": ensembl_id}},
    )["data"]["target"]
    tract = t.get("tractability") or []
    approved = sorted({x["modality"] for x in tract if x.get("label") == "Approved Drug" and x.get("value")})
    safety = sorted({s["event"] for s in (t.get("safetyLiabilities") or []) if s.get("event")})
    assoc = t["associatedDiseases"]
    return {
        "associated_disease_count": assoc["count"],
        "approved_drug_modalities": approved,
        "safety_liability_count": len(safety),
        "sample_safety_liabilities": safety[:5],
        "top_3_diseases": [
            {"id": r["disease"]["id"], "name": r["disease"]["name"], "score": round(float(r["score"]), 4)}
            for r in assoc["rows"]
        ],
    }


def fetch_oa_trials() -> list[dict]:
    qs = urllib.parse.urlencode({
        "query.cond": "Osteoarthritis",
        "query.term": "sprifermin OR lorecivivint OR tanezumab OR fasinumab OR DMOAD",
        "pageSize": 30,
    })
    studies = http_get_json(f"https://clinicaltrials.gov/api/v2/studies?{qs}").get("studies", [])
    rows = []
    for s in studies:
        ps = s.get("protocolSection", {})
        ident = ps.get("identificationModule", {})
        phases = ps.get("designModule", {}).get("phases") or []
        if not any(p in {"PHASE2", "PHASE3"} for p in phases):
            continue
        status = ps.get("statusModule", {}).get("overallStatus")
        primaries = [o.get("measure", "") for o in ps.get("outcomesModule", {}).get("primaryOutcomes", [])]
        joined = " ".join(primaries).lower()
        has_sym = any(k in joined for k in SYMPTOM_KW)
        has_str = any(k in joined for k in STRUCT_KW)
        if has_sym and has_str:
            cat = "co_primary_both"
        elif has_str:
            cat = "structure_only"
        elif has_sym:
            cat = "symptom_only"
        else:
            cat = "safety_or_other"
        rows.append({
            "nct_id": ident.get("nctId"),
            "brief_title": ident.get("briefTitle"),
            "phases": phases,
            "overall_status": status,
            "primary_endpoint_category": cat,
            "primary_outcomes": primaries[:3],
        })
    return rows


def main() -> int:
    print("HLTH-20145 Live Crossref / Ensembl / Open Targets v4 / ClinicalTrials.gov v2 OA Audit")
    print("=" * 90)

    lit = {k: fetch_crossref(d) for k, d in DOIS}
    for k, v in lit.items():
        print(f"Crossref {v['doi']} ({v['year']}, cites={v['citation_count_crossref']}): {v['title'][:62]}")

    print("-" * 90)
    genes = []
    for sym, role, desc in OA_TARGETS:
        ens = fetch_ensembl(sym)
        ot = fetch_opentargets(ens["ensembl_id"])
        genes.append({"symbol": sym, "role": role, "description": desc, "ensembl": ens, "opentargets_v4": ot})
        print(
            f"{sym:7s} | {ens['ensembl_id']} | OT_diseases={ot['associated_disease_count']:4d} "
            f"| safety={ot['safety_liability_count']:2d} | approved={ot['approved_drug_modalities']}"
        )

    print("-" * 90)
    trials = fetch_oa_trials()
    cat_counts = {
        "co_primary_both": sum(1 for t in trials if t["primary_endpoint_category"] == "co_primary_both"),
        "structure_only": sum(1 for t in trials if t["primary_endpoint_category"] == "structure_only"),
        "symptom_only": sum(1 for t in trials if t["primary_endpoint_category"] == "symptom_only"),
        "safety_or_other": sum(1 for t in trials if t["primary_endpoint_category"] == "safety_or_other"),
    }
    n_terminated = sum(1 for t in trials if t["overall_status"] == "TERMINATED")
    print(
        f"Phase II/III OA DMOAD/anti-NGF trials audited: {len(trials)} "
        f"(TERMINATED={n_terminated}, co_primary_both={cat_counts['co_primary_both']}, "
        f"symptom_only={cat_counts['symptom_only']}, structure_only={cat_counts['structure_only']}, "
        f"safety_or_other={cat_counts['safety_or_other']})"
    )

    pct_lacking_coprimary = round(
        100.0 * (len(trials) - cat_counts["co_primary_both"]) / len(trials), 1
    ) if trials else 0.0

    summary = {
        "oa_targets_audited": len(genes),
        "approved_dmoads_in_panel": [],
        "targets_with_any_approved_drug_ot": [
            g["symbol"] for g in genes if g["opentargets_v4"]["approved_drug_modalities"]
        ],
        "ngf_safety_liabilities": next(g["opentargets_v4"]["safety_liability_count"] for g in genes if g["symbol"] == "NGF"),
        "phase2_3_trials_audited": len(trials),
        "phase2_3_trials_terminated": n_terminated,
        "phase2_3_endpoint_breakdown": cat_counts,
        "pct_trials_lacking_structure_symptom_coprimary": pct_lacking_coprimary,
    }

    report = {
        "problem_id": "HLTH-20145",
        "audit_utc_timestamp": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "summary": summary,
        "crossref_literature_baseline": lit,
        "oa_targets": genes,
        "clinicaltrials_v2_phase2_3_oa_trials": trials,
    }

    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-audit-hlth20145-results.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print("-" * 90)
    print(f"Phase II/III trials lacking structure+symptom co-primary: {pct_lacking_coprimary}% (TERMINATED={n_terminated})")
    print(f"Wrote {out_path}")
    return 0 if (len(genes) == len(OA_TARGETS) and len(trials) > 0) else 1


if __name__ == "__main__":
    raise SystemExit(main())
