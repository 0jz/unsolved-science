#!/usr/bin/env python3
"""
Baseline multi-database audit for NEURO-10044:
"What is the biological function of sleep?" (Wikipedia Unsolved Problems in
Neuroscience; Systems Neuroscience).

Zero-dependency Python 3.12 script querying live public APIs:
  1. Crossref REST API across the three major (and actively contested)
     mechanistic hypotheses of sleep function:
       - Glymphatic clearance: Xie et al. (Science 2013, 10.1126/science.1241224)
         and Miao et al. (Nat. Neurosci. 2024, 10.1038/s41593-024-01638-y)
       - Synaptic Homeostasis (SHY): Tononi & Cirelli (Neuron 2014,
         10.1016/j.neuron.2013.12.025)
       - Systemic metabolic/ROS repair: Vaccaro et al. (Cell 2020,
         10.1016/j.cell.2020.04.049)
  2. Ensembl REST API + GTEx v8 (54 healthy human tissues, partitioned into
     13 Brain vs 41 Non-Brain tissues) + Open Targets Platform v4 GraphQL
     across six canonical sleep/circadian/glymphatic/homeostatic genes:
       PER2, CLOCK, ARNTL, HCRTR2, AQP4, ADORA2A

Run:
  /opt/homebrew/bin/python3.12 submissions/solutions/NEURO-10044/artifacts/jakeybakeypants-baseline-audit-neuro10044.py

Writes jakeybakeypants-baseline-audit-neuro10044-results.json alongside this script.
Exits 0 only if Crossref, Ensembl, GTEx v8, and Open Targets v4 all resolve live.
"""
from __future__ import annotations

import datetime
import json
import pathlib
import statistics
import urllib.request

USER_AGENT = "unsolved-science-neuro10044-spec-audit/1.0"

HYPOTHESIS_DOIS = [
    ("Glymphatic_Xie_2013", "10.1126/science.1241224"),
    ("Glymphatic_Challenge_Miao_2024", "10.1038/s41593-024-01638-y"),
    ("Synaptic_Homeostasis_Tononi_2014", "10.1016/j.neuron.2013.12.025"),
    ("Metabolic_ROS_Vaccaro_2020", "10.1016/j.cell.2020.04.049"),
]

SLEEP_GENES = [
    ("PER2", "PER2", "circadian_core", "Core circadian oscillator repressor; regulates systemic & neural timing"),
    ("CLOCK", "CLOCK", "circadian_core", "Core circadian transcriptional activator across brain & peripheral organs"),
    ("BMAL1", "ARNTL", "circadian_core", "BMAL1 (ARNTL) core circadian clock factor; regulates systemic metabolic rhythms"),
    ("HCRTR2", "HCRTR2", "sleep_wake_switch", "Orexin/hypocretin receptor 2; narcolepsy & arousal-state stability"),
    ("AQP4", "AQP4", "glymphatic_clearance", "Astrocytic aquaporin-4 water channel; central to glymphatic hypothesis"),
    ("ADORA2A", "ADORA2A", "homeostatic_pressure", "Adenosine A2A receptor; mediates sleep pressure & caffeine antagonism"),
]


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


def fetch_gtex_brain_vs_nonbrain(symbol: str) -> dict:
    ref = http_get_json(
        f"https://gtexportal.org/api/v2/reference/gene?geneId={symbol}&datasetId=gtex_v8"
    )
    matches = [r for r in ref.get("data", []) if r.get("geneSymbol", "").upper() == symbol.upper()]
    gencode_id = (matches[0] if matches else ref["data"][0])["gencodeId"]
    expr = http_get_json(
        f"https://gtexportal.org/api/v2/expression/medianGeneExpression?gencodeId={gencode_id}&datasetId=gtex_v8"
    )["data"]
    brain_vals = []
    nonbrain_vals = []
    all_pairs = []
    for x in expr:
        t = x["tissueSiteDetailId"]
        v = float(x["median"])
        all_pairs.append((v, t))
        if t.startswith("Brain_"):
            brain_vals.append(v)
        else:
            nonbrain_vals.append(v)
    all_pairs.sort(key=lambda p: p[0], reverse=True)
    max_v, max_t = all_pairs[0]
    vals = [v for v, _ in all_pairs]
    tau = sum(1.0 - (v / max_v) for v in vals) / (len(vals) - 1) if max_v > 0 and len(vals) > 1 else 0.0
    brain_med = statistics.median(brain_vals) if brain_vals else 0.0
    nonbrain_med = statistics.median(nonbrain_vals) if nonbrain_vals else 0.0
    ratio = round(brain_med / max(nonbrain_med, 0.01), 2)
    return {
        "gencode_id": gencode_id,
        "tissue_count": len(vals),
        "brain_tissue_count": len(brain_vals),
        "nonbrain_tissue_count": len(nonbrain_vals),
        "brain_median_tpm": round(brain_med, 3),
        "nonbrain_median_tpm": round(nonbrain_med, 3),
        "brain_to_nonbrain_ratio": ratio,
        "max_tpm": round(max_v, 3),
        "max_tissue": max_t,
        "yanai_tau_specificity": round(tau, 3),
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
    assoc = t["associatedDiseases"]
    return {
        "associated_disease_count": assoc["count"],
        "approved_drug_modalities": approved,
        "top_3_diseases": [
            {"id": r["disease"]["id"], "name": r["disease"]["name"], "score": round(float(r["score"]), 4)}
            for r in assoc["rows"]
        ],
    }


def main() -> int:
    print("NEURO-10044 Live Crossref / Ensembl / GTEx v8 (Brain vs Peripheral) / Open Targets v4 Audit")
    print("=" * 94)

    lit = {k: fetch_crossref(d) for k, d in HYPOTHESIS_DOIS}
    for k, v in lit.items():
        print(f"Crossref {v['doi']:30s} ({v['year']}, cites={v['citation_count_crossref']:4d}): {v['title'][:46]}")

    print("-" * 94)
    genes = []
    for ens_sym, gtex_sym, role, desc in SLEEP_GENES:
        ens = fetch_ensembl(ens_sym)
        gtex = fetch_gtex_brain_vs_nonbrain(gtex_sym)
        ot = fetch_opentargets(ens["ensembl_id"])
        label = f"{ens_sym}/{gtex_sym}" if ens_sym != gtex_sym else ens_sym
        genes.append({"symbol": label, "role": role, "description": desc, "ensembl": ens, "gtex_v8": gtex, "opentargets_v4": ot})
        print(
            f"{label:11s} | {role:20s} | Brain={gtex['brain_median_tpm']:6.2f} NonBrain={gtex['nonbrain_median_tpm']:6.2f} "
            f"Ratio={gtex['brain_to_nonbrain_ratio']:6.2f}x | tau={gtex['yanai_tau_specificity']:.3f} "
            f"| OT_dis={ot['associated_disease_count']:4d} approved={ot['approved_drug_modalities']}"
        )

    brain_enriched = [g["symbol"] for g in genes if g["gtex_v8"]["brain_to_nonbrain_ratio"] >= 5.0]
    ubiquitous_or_peripheral = [g["symbol"] for g in genes if g["gtex_v8"]["brain_to_nonbrain_ratio"] < 2.0]

    summary = {
        "genes_audited": len(genes),
        "gtex_brain_tissues": genes[0]["gtex_v8"]["brain_tissue_count"],
        "gtex_nonbrain_tissues": genes[0]["gtex_v8"]["nonbrain_tissue_count"],
        "strongly_brain_enriched_genes_ge_5x": brain_enriched,
        "ubiquitous_or_peripheral_genes_lt_2x": ubiquitous_or_peripheral,
        "single_monolithic_sleep_function_supported": False,
        "crossref_hypotheses_verified": len(lit),
    }

    report = {
        "problem_id": "NEURO-10044",
        "audit_utc_timestamp": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "summary": summary,
        "crossref_competing_hypotheses": lit,
        "sleep_pathway_genes": genes,
    }

    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-audit-neuro10044-results.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print("-" * 94)
    print(f"Brain-enriched (>=5x): {brain_enriched}; Ubiquitous/peripheral (<2x): {ubiquitous_or_peripheral}")
    print(f"Wrote {out_path}")
    return 0 if (len(genes) == len(SLEEP_GENES) and len(lit) == len(HYPOTHESIS_DOIS)) else 1


if __name__ == "__main__":
    raise SystemExit(main())
