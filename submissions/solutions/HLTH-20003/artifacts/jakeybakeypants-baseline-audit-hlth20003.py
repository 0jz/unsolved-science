#!/usr/bin/env python3
"""
Zero-dependency Python 3.12 live API baseline audit for HLTH-20003:
"Tumor Necrosis Factor and Motoneuronal Degeneration: An Open Problem"
(Neuroimmunomodulation, 2001; DOI: 10.1159/000049024)

Queries live public APIs:
  1. Crossref REST API: verifies the primary 2001 Neuroimmunomodulation paper.
  2. Open Targets Platform v4 GraphQL API: compares ALS (MONDO_0004976) genetic vs.
     overall/literature association scores across the TNF/TNFR1/TNFR2/RIPK1 axis
     (TNF, TNFRSF1A, TNFRSF1B, RIPK1) versus canonical causal ALS genes (SOD1, TARDBP),
     exposing the TNFR1-neurotoxic vs. TNFR2-neuroprotective dual-signaling paradox
     and weak human causal genetics for pan-TNF blockade.
  3. ClinicalTrials.gov v2 REST API: audits ALS interventional trials targeting
     TNF-alpha / pan-TNF / RIPK1 pathways vs. total ALS interventional trials,
     quantifying Phase 3 attrition and peripheral-cytokine-surrogate loopholes.

Produces: jakeybakeypants-baseline-results-hlth20003.json
"""

from __future__ import annotations

import json
import sys
import time
import urllib.parse
import urllib.request
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

USER_AGENT = "unsolved-science-spec-audit/1.0 (HLTH-20003; mailto:audit@unsolved-science.org)"
TIMEOUT_SEC = 25


def http_json(url: str, data: dict[str, Any] | None = None) -> dict[str, Any]:
    headers = {"User-Agent": USER_AGENT, "Accept": "application/json"}
    body = None
    if data is not None:
        body = json.dumps(data).encode("utf-8")
        headers["Content-Type"] = "application/json"
    req = urllib.request.Request(url, data=body, headers=headers)
    with urllib.request.urlopen(req, timeout=TIMEOUT_SEC) as resp:
        raw = resp.read().decode("utf-8").strip()
        return json.loads(raw) if raw else {}


def query_crossref(doi: str) -> dict[str, Any]:
    url = f"https://api.crossref.org/works/{urllib.parse.quote(doi, safe='')}"
    payload = http_json(url)
    msg = payload["message"]
    title = (msg.get("title") or [""])[0]
    journal = (msg.get("container-title") or [""])[0]
    authors = [
        f"{a.get('given', '')} {a.get('family', '')}".strip()
        for a in (msg.get("author") or [])[:5]
    ]
    year = None
    for key in ("published-print", "published-online", "issued", "created"):
        parts = (msg.get(key) or {}).get("date-parts")
        if parts and parts[0]:
            year = parts[0][0]
            break
    return {
        "doi": doi,
        "title": title,
        "journal": journal,
        "year": year,
        "authors_first5": authors,
        "is_referenced_by_count": msg.get("is-referenced-by-count"),
        "type": msg.get("type"),
    }


def query_open_targets_als(ensembl_id: str, symbol: str) -> dict[str, Any]:
    url = "https://api.platform.opentargets.org/api/v4/graphql"
    gql = """
    query TargetALS($ensemblId: String!) {
      target(ensemblId: $ensemblId) {
        id
        approvedSymbol
        associatedDiseases(Bs: ["MONDO_0004976"]) {
          rows {
            disease { id name }
            score
            datatypeScores { id score }
          }
        }
      }
    }
    """
    resp = http_json(url, data={"query": gql, "variables": {"ensemblId": ensembl_id}})
    target = (resp.get("data") or {}).get("target") or {}
    rows = (target.get("associatedDiseases") or {}).get("rows") or []
    if not rows:
        return {
            "symbol": symbol,
            "ensembl_id": ensembl_id,
            "als_overall_score": 0.0,
            "als_genetic_association": 0.0,
            "als_known_drug": 0.0,
            "als_literature": 0.0,
        }
    row = rows[0]
    dt = {x["id"]: round(float(x["score"]), 4) for x in row.get("datatypeScores", [])}
    return {
        "symbol": target.get("approvedSymbol", symbol),
        "ensembl_id": ensembl_id,
        "als_overall_score": round(float(row["score"]), 4),
        "als_genetic_association": dt.get("genetic_association", 0.0),
        "als_known_drug": dt.get("known_drug", 0.0),
        "als_literature": dt.get("literature", 0.0),
    }


def query_ctgov_als_trials(term: str | None = None, page_size: int = 50) -> dict[str, Any]:
    params: dict[str, Any] = {
        "query.cond": "Amyotrophic Lateral Sclerosis",
        "filter.advanced": "AREA[StudyType]INTERVENTIONAL",
        "countTotal": "true",
        "pageSize": page_size,
    }
    if term:
        params["query.term"] = term
    url = "https://clinicaltrials.gov/api/v2/studies?" + urllib.parse.urlencode(params)
    resp = http_json(url)
    studies = resp.get("studies", [])
    total = int(resp.get("totalCount", len(studies)))

    phase_counts: dict[str, int] = {}
    status_counts: dict[str, int] = {}
    sample_trials = []
    for st in studies:
        proto = st.get("protocolSection", {})
        ident = proto.get("identificationModule", {})
        status = proto.get("statusModule", {}).get("overallStatus", "UNKNOWN")
        phases = proto.get("designModule", {}).get("phases") or ["NA"]
        status_counts[status] = status_counts.get(status, 0) + 1
        for ph in phases:
            phase_counts[ph] = phase_counts.get(ph, 0) + 1
        if len(sample_trials) < 10:
            sample_trials.append({
                "nct_id": ident.get("nctId"),
                "title": ident.get("briefTitle"),
                "status": status,
                "phases": phases,
            })

    return {
        "query_term": term or "ALL_ALS_INTERVENTIONAL",
        "total_count": total,
        "sampled_count": len(studies),
        "status_counts_in_sample": status_counts,
        "phase_counts_in_sample": phase_counts,
        "sample_trials": sample_trials,
    }


def main() -> int:
    out_path = Path(__file__).resolve().parent / "jakeybakeypants-baseline-results-hlth20003.json"

    crossref_meta = query_crossref("10.1159/000049024")
    time.sleep(0.2)

    targets = [
        ("ENSG00000232810", "TNF", "TNF/TNFR axis (ligand)"),
        ("ENSG00000067182", "TNFRSF1A", "TNFR1 (pro-apoptotic / necroptotic)"),
        ("ENSG00000028137", "TNFRSF1B", "TNFR2 (neuroprotective / Treg)"),
        ("ENSG00000137275", "RIPK1", "Downstream TNFR1 necroptosis kinase"),
        ("ENSG00000142168", "SOD1", "Canonical causal ALS control"),
        ("ENSG00000120948", "TARDBP", "Canonical causal ALS control"),
    ]
    ot_rows = []
    for ensg, sym, role in targets:
        row = query_open_targets_als(ensg, sym)
        row["role"] = role
        ot_rows.append(row)
        time.sleep(0.15)

    als_all = query_ctgov_als_trials(term=None, page_size=1)
    time.sleep(0.2)
    als_tnf = query_ctgov_als_trials(
        term="TNF OR thalidomide OR pentoxifylline OR etanercept OR infliximab OR adalimumab OR RIPK1 OR SAR443820 OR DNL747",
        page_size=50,
    )

    tnf_axis_gen_max = max(r["als_genetic_association"] for r in ot_rows[:4])
    causal_als_gen_min = min(r["als_genetic_association"] for r in ot_rows[4:])

    result = {
        "problem_id": "HLTH-20003",
        "audit_timestamp_utc": datetime.now(timezone.utc).isoformat(),
        "python_version": sys.version.split()[0],
        "literature_crossref": crossref_meta,
        "open_targets_v4_als_audit": ot_rows,
        "clinicaltrials_v2_als_audit": {
            "total_als_interventional_trials": als_all["total_count"],
            "tnf_ripk1_pathway_als_trials": als_tnf,
            "tnf_ripk1_share_of_als_trials_pct": (
                round(100.0 * als_tnf["total_count"] / als_all["total_count"], 2)
                if als_all["total_count"]
                else 0.0
            ),
        },
        "key_loophole_findings": {
            "generic_tier3_template_and_placeholder_verifier": (
                f"HLTH-20003 cites a 2001 Neuroimmunomodulation review ({crossref_meta['is_referenced_by_count']} "
                "Crossref citations) with a generic tier3_hybrid_lab / protocol_peer_review template and "
                "placeholder verifier 'verifiers/pending/hlth-20003' lacking any quantitative endpoints."
            ),
            "tnfr1_vs_tnfr2_dual_signaling_and_weak_human_genetics": (
                f"Open Targets v4 for ALS (MONDO_0004976) shows max genetic_association across the TNF/TNFR1/TNFR2/RIPK1 "
                f"axis is {tnf_axis_gen_max} vs. >= {causal_als_gen_min} for causal ALS controls (SOD1/TARDBP). "
                "Treating 'TNF inhibition' as a monolithic target ignores the opposing roles of pro-apoptotic TNFR1 "
                "(TNFRSF1A) and neuroprotective/remyelinating TNFR2 (TNFRSF1B)."
            ),
            "peripheral_cytokine_surrogate_and_bbb_penetrance_loophole": (
                f"ClinicalTrials.gov v2 lists {als_tnf['total_count']} TNF/RIPK1-pathway ALS interventional trials "
                f"out of {als_all['total_count']:,} total ALS interventional trials. Preclinical rodent SOD1-G93A "
                "or peripheral serum TNF-alpha reductions do not translate unless BBB-penetrant, receptor-selective "
                "(TNFR1-antagonist / TNFR2-sparing or CNS RIPK1-inhibitor) interventions demonstrate CSF target "
                "engagement and clinical ALSFRS-R / survival benefit."
            ),
        },
    }

    out_path.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({
        "crossref_citations": crossref_meta["is_referenced_by_count"],
        "tnf_axis_max_genetic_als": tnf_axis_gen_max,
        "causal_als_min_genetic_als": causal_als_gen_min,
        "als_total_interventional": als_all["total_count"],
        "als_tnf_ripk1_trials": als_tnf["total_count"],
    }, indent=2))
    print(f"Wrote {out_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
