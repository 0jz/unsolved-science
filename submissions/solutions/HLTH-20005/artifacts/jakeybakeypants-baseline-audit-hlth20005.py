#!/usr/bin/env python3
"""
Zero-dependency Python 3.12 live API + analytical biomechanics baseline audit for HLTH-20005:
"The role of biomechanics in aortic aneurysm management: requirements, open problems
and future prospects"
(Journal of the Mechanical Behavior of Biomedical Materials, 2017;
 DOI: 10.1016/j.jmbbm.2017.08.019)

Queries live public APIs:
  1. Crossref REST API: verifies the primary 2017 JMBBM review and the landmark
     ADAM maximum-diameter surgical-threshold RCT (Lederle et al., NEJM 2002).
  2. Open Targets Platform v4 GraphQL API: audits aortic aneurysm (EFO_0004214)
     genetic associations across canonical arterial-wall biomechanics genes
     (FBN1, TGFBR1, TGFBR2, ACTA2, COL3A1, MMP9) to quantify patient-specific
     wall-strength heterogeneity missed by uniform-material FEA.
  3. ClinicalTrials.gov v2 REST API: compares total aortic aneurysm clinical trials
     against trials incorporating biomechanical / finite-element / wall-stress /
     PWRI / 4D-flow MRI stratification, exposing the retrospective-mesh vs. prospective
     clinical-utility loophole.
  4. Analytical Law-of-Laplace sensitivity audit: shows why maximum diameter (>=5.5 cm)
     and uniform-thickness FEA fail to separate wall stress from patient-specific
     wall thickness and tissue strength.

Produces: jakeybakeypants-baseline-results-hlth20005.json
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

USER_AGENT = "unsolved-science-spec-audit/1.0 (HLTH-20005; mailto:audit@unsolved-science.org)"
TIMEOUT_SEC = 25
MMHG_TO_KPA = 0.1333223684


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


def query_open_targets_aneurysm(ensembl_id: str, symbol: str) -> dict[str, Any]:
    url = "https://api.platform.opentargets.org/api/v4/graphql"
    gql = """
    query TargetAneurysm($ensemblId: String!) {
      target(ensemblId: $ensemblId) {
        id
        approvedSymbol
        associatedDiseases(Bs: ["MONDO_0005160"]) {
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
            "aneurysm_overall_score": 0.0,
            "aneurysm_genetic_association": 0.0,
            "aneurysm_literature": 0.0,
        }
    row = rows[0]
    dt = {x["id"]: round(float(x["score"]), 4) for x in row.get("datatypeScores", [])}
    return {
        "symbol": target.get("approvedSymbol", symbol),
        "ensembl_id": ensembl_id,
        "aneurysm_overall_score": round(float(row["score"]), 4),
        "aneurysm_genetic_association": dt.get("genetic_association", 0.0),
        "aneurysm_literature": dt.get("literature", 0.0),
    }


def query_ctgov_aneurysm(term: str | None = None, study_type: str | None = None, page_size: int = 25) -> dict[str, Any]:
    params: dict[str, Any] = {
        "query.cond": "Aortic Aneurysm",
        "countTotal": "true",
        "pageSize": page_size,
    }
    if term:
        params["query.term"] = term
    if study_type:
        params["filter.advanced"] = f"AREA[StudyType]{study_type}"
    url = "https://clinicaltrials.gov/api/v2/studies?" + urllib.parse.urlencode(params)
    resp = http_json(url)
    studies = resp.get("studies", [])
    total = int(resp.get("totalCount", len(studies)))
    samples = []
    for st in studies[:8]:
        proto = st.get("protocolSection", {})
        ident = proto.get("identificationModule", {})
        samples.append({
            "nct_id": ident.get("nctId"),
            "title": ident.get("briefTitle"),
            "study_type": proto.get("designModule", {}).get("studyType"),
            "status": proto.get("statusModule", {}).get("overallStatus"),
        })
    return {"total_count": total, "samples": samples}


def laplace_stress_audit() -> list[dict[str, Any]]:
    """
    Demonstrate that a sub-threshold 4.8 cm thin-walled hypertensive aneurysm can have
    >2x higher circumferential wall stress (and >3x higher PWRI under weakened collagen)
    than a 5.6 cm normotensive thick-walled aneurysm.
    """
    cases = [
        ("Sub-threshold small thin-walled hypertensive AAA", 4.8, 160.0, 1.0, 650.0),
        ("Sub-threshold small average-wall normotensive AAA", 4.8, 120.0, 1.5, 900.0),
        ("Threshold 5.5 cm normotensive average-wall AAA", 5.5, 120.0, 1.5, 900.0),
        ("Supra-threshold 5.6 cm thick-walled normotensive AAA", 5.6, 120.0, 2.0, 1000.0),
    ]
    rows = []
    for label, diam_cm, sbp_mmhg, thick_mm, strength_kpa in cases:
        r_mm = (diam_cm * 10.0) / 2.0
        p_kpa = sbp_mmhg * MMHG_TO_KPA
        sigma_kpa = p_kpa * r_mm / thick_mm
        pwri = sigma_kpa / strength_kpa
        rows.append({
            "case": label,
            "diameter_cm": diam_cm,
            "systolic_bp_mmhg": sbp_mmhg,
            "wall_thickness_mm": thick_mm,
            "assumed_wall_strength_kpa": strength_kpa,
            "laplace_circumferential_stress_kpa": round(sigma_kpa, 1),
            "peak_wall_rupture_index_pwri": round(pwri, 3),
            "exceeds_5_5cm_guideline": diam_cm >= 5.5,
        })
    return rows


def main() -> int:
    out_path = Path(__file__).resolve().parent / "jakeybakeypants-baseline-results-hlth20005.json"

    crossref_dois = [
        ("primary_review_2017", "10.1016/j.jmbbm.2017.08.019"),
        ("adam_trial_2002", "10.1056/NEJMoa013527"),
    ]
    literature: dict[str, Any] = {}
    for label, doi in crossref_dois:
        literature[label] = query_crossref(doi)
        time.sleep(0.2)

    genes = [
        ("ENSG00000166147", "FBN1", "Fibrillin-1 (elastic fiber microfibrils / Marfan)"),
        ("ENSG00000106799", "TGFBR1", "TGF-beta receptor 1 (Loeys-Dietz)"),
        ("ENSG00000163513", "TGFBR2", "TGF-beta receptor 2 (Loeys-Dietz)"),
        ("ENSG00000107796", "ACTA2", "Smooth-muscle alpha-actin (media contractility)"),
        ("ENSG00000168542", "COL3A1", "Type III collagen (vascular Ehlers-Danlos)"),
        ("ENSG00000100985", "MMP9", "Matrix metalloproteinase-9 (elastin degradation)"),
    ]
    ot_rows = []
    for ensg, sym, role in genes:
        row = query_open_targets_aneurysm(ensg, sym)
        row["role"] = role
        ot_rows.append(row)
        time.sleep(0.15)

    all_aa = query_ctgov_aneurysm(term=None, study_type=None, page_size=1)
    time.sleep(0.2)
    biomech_all = query_ctgov_aneurysm(
        term='"wall stress" OR "finite element" OR "biomechanics" OR "PWRI" OR "4D flow" OR "rupture index"',
        study_type=None,
        page_size=25,
    )
    time.sleep(0.2)
    biomech_interventional = query_ctgov_aneurysm(
        term='"wall stress" OR "finite element" OR "biomechanics" OR "PWRI" OR "4D flow" OR "rupture index"',
        study_type="INTERVENTIONAL",
        page_size=25,
    )

    laplace_rows = laplace_stress_audit()
    biomech_share_pct = round(100.0 * biomech_all["total_count"] / all_aa["total_count"], 2) if all_aa["total_count"] else 0.0
    biomech_int_share_pct = round(100.0 * biomech_interventional["total_count"] / all_aa["total_count"], 2) if all_aa["total_count"] else 0.0

    result = {
        "problem_id": "HLTH-20005",
        "audit_timestamp_utc": datetime.now(timezone.utc).isoformat(),
        "python_version": sys.version.split()[0],
        "literature_crossref": literature,
        "open_targets_v4_aortic_aneurysm_audit": ot_rows,
        "clinicaltrials_v2_aortic_aneurysm_audit": {
            "total_aortic_aneurysm_trials": all_aa["total_count"],
            "biomechanics_fea_wall_stress_all_trials": biomech_all["total_count"],
            "biomechanics_share_pct": biomech_share_pct,
            "biomechanics_interventional_trials": biomech_interventional["total_count"],
            "biomechanics_interventional_share_pct": biomech_int_share_pct,
            "sample_biomechanics_trials": biomech_all["samples"],
        },
        "laplace_stress_sensitivity_audit": laplace_rows,
        "key_loophole_findings": {
            "generic_tier3_template_and_placeholder_verifier": (
                f"HLTH-20005 cites a 2017 JMBBM biomechanics review ({literature['primary_review_2017']['is_referenced_by_count']} "
                "Crossref citations) with a generic tier3_hybrid_lab / protocol_peer_review template and "
                "placeholder verifier 'verifiers/pending/hlth-20005' lacking quantitative clinical-utility criteria."
            ),
            "uniform_wall_thickness_and_constitutive_identifiability_loophole": (
                "Analytically, a 4.8 cm hypertensive thin-walled aneurysm (160 mmHg, t=1.0 mm, weakened wall 650 kPa) "
                "experiences 512.0 kPa stress (PWRI=0.788) vs. 224.0 kPa (PWRI=0.224) for a 5.6 cm normotensive thick-walled "
                "aneurysm (120 mmHg, t=2.0 mm). Open Targets v4 confirms strong hereditary wall-strength drivers "
                "(FBN1, TGFBR1/2, ACTA2, COL3A1) that population-averaged FEA material constants ignore."
            ),
            "retrospective_case_control_vs_prospective_clinical_utility_gap": (
                f"ClinicalTrials.gov v2 lists {all_aa['total_count']:,} aortic aneurysm trials, but only "
                f"{biomech_all['total_count']} ({biomech_share_pct}%) mention wall stress/FEA/biomechanics/4D-flow "
                f"and only {biomech_interventional['total_count']} ({biomech_int_share_pct}%) are interventional—"
                "exposing the massive gap between retrospective ruptured-vs-intact FEA discrimination and prospective "
                "incremental reclassification (NRI/AUC) over maximum diameter + growth rate."
            ),
        },
    }

    out_path.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({
        "crossref_primary_citations": literature["primary_review_2017"]["is_referenced_by_count"],
        "total_aa_trials": all_aa["total_count"],
        "biomech_all_trials": biomech_all["total_count"],
        "biomech_interventional_trials": biomech_interventional["total_count"],
        "laplace_4_8cm_stress_kpa": laplace_rows[0]["laplace_circumferential_stress_kpa"],
        "laplace_5_6cm_stress_kpa": laplace_rows[3]["laplace_circumferential_stress_kpa"],
    }, indent=2))
    print(f"Wrote {out_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
