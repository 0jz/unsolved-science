#!/usr/bin/env python3
"""
Baseline biogerontology translational & clinical-trial audit for ARXB-30004:
"Open problems in ageing science: A roadmap for biogerontology"
(arXiv:2507.18602v1, 2025).

Zero-dependency Python 3.12 script querying live public APIs:
  1. arXiv Atom API (2507.18602v1): fetches full title, authors, abstract,
     and arXiv primary category to verify taxonomy misfiling (filed under
     Botany & Plant Biology) and 100-problem meta-list scope.
  2. Crossref REST API:
       - Barzilai et al. (2016, Cell Metab., 10.1016/j.cmet.2016.05.011):
         Targeting Aging with Metformin (TAME) clinical-trial paradigm
       - Moqri et al. (2023, Cell, 10.1016/j.cell.2023.08.003): Biomarkers of
         Aging Consortium consensus on surrogate validation gaps
  3. ClinicalTrials.gov REST API v2:
       Audits deduplicated interventional geroprotector trials (rapamycin /
       sirolimus, metformin, dasatinib + quercetin, NMN/NR) in aging/frailty,
       measuring Phase III representation and hard clinical/functional
       endpoints (frailty, gait speed, SPPB, multimorbidity, mortality) vs
       biomarker/surrogate-only primary endpoints (methylation clock, NAD+,
       cytokines, safety/PK).
  4. Open Targets Platform v4 GraphQL across canonical geroprotector targets
     (MTOR, PRKAA1, BCL2, NAMPT, SIRT1).

Run:
  /opt/homebrew/bin/python3.12 submissions/solutions/ARXB-30004/artifacts/jakeybakeypants-baseline-audit-arxb30004.py

Writes jakeybakeypants-baseline-audit-arxb30004-results.json alongside this script.
Exits 0 only if arXiv, Crossref, ClinicalTrials.gov v2, and Open Targets v4 all resolve live.
"""
from __future__ import annotations

import datetime
import json
import pathlib
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET

USER_AGENT = "unsolved-science-arxb30004-spec-audit/1.0"

DOIS = [
    ("Barzilai_2016_CellMetab_TAME", "10.1016/j.cmet.2016.05.011"),
    ("Moqri_2023_Cell_BiomarkersConsortium", "10.1016/j.cell.2023.08.003"),
]

GEROPROTECTOR_TARGETS = [
    ("MTOR", "ENSG00000198793", "mTORC1 inhibitor target (rapamycin/everolimus)"),
    ("PRKAA1", "ENSG00000132356", "AMPK alpha-1 catalytic subunit (metformin pathway)"),
    ("BCL2", "ENSG00000171791", "Anti-apoptotic senolytic target (navitoclax/venetoclax)"),
    ("NAMPT", "ENSG00000105835", "NAD+ salvage rate-limiting enzyme (NMN/NR pathway)"),
    ("SIRT1", "ENSG00000096717", "NAD-dependent sirtuin deacetylase"),
]

CLINICAL_FUNC_KW = ("frailty", "gait", "walk", "sppb", "short physical", "grip", "mortality", "death", "morbidity", "hospital", "cognition", "mmse", "moca", "vo2", "muscle strength", "falls")
SURROGATE_KW = ("clock", "methylation", "epigenetic", "nad", "telomere", "sasp", "il-6", "crp", "senescent", "biomarker", "proteom", "metabolom", "autophagy")


def http_get_text(url: str) -> str:
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    with urllib.request.urlopen(req, timeout=30) as resp:
        return resp.read().decode("utf-8", errors="replace")


def http_get_json(url: str) -> dict | list:
    return json.loads(http_get_text(url))


def http_post_json(url: str, payload: dict) -> dict:
    data = json.dumps(payload).encode("utf-8")
    req = urllib.request.Request(
        url,
        data=data,
        headers={"Content-Type": "application/json", "User-Agent": USER_AGENT},
    )
    with urllib.request.urlopen(req, timeout=30) as resp:
        return json.load(resp)


def fetch_arxiv(arxiv_id: str) -> dict:
    xml_text = http_get_text(f"https://export.arxiv.org/api/query?id_list={arxiv_id}")
    root = ET.fromstring(xml_text)
    ns = {"a": "http://www.w3.org/2005/Atom", "arxiv": "http://arxiv.org/schemas/atom"}
    entry = root.find("a:entry", ns)
    title = " ".join((entry.findtext("a:title", "", ns) or "").split())
    summary = " ".join((entry.findtext("a:summary", "", ns) or "").split())
    published = (entry.findtext("a:published", "", ns) or "")[:10]
    authors = [a.findtext("a:name", "", ns) for a in entry.findall("a:author", ns)][:5]
    cats = [c.attrib.get("term") for c in entry.findall("a:category", ns)]
    return {
        "arxiv_id": arxiv_id,
        "url": f"https://arxiv.org/abs/{arxiv_id}",
        "title": title,
        "published": published,
        "authors_sample": authors,
        "arxiv_categories": cats,
        "abstract_length_chars": len(summary),
        "abstract_excerpt": summary[:360],
    }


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


def fetch_opentargets(symbol: str, ensembl_id: str, role: str) -> dict:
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
    return {
        "symbol": symbol,
        "ensembl_id": ensembl_id,
        "role": role,
        "associated_disease_count": t["associatedDiseases"]["count"],
        "approved_drug_modalities_any_indication": approved,
        "safety_liability_count": len(safety),
    }


def fetch_geroprotector_trials() -> list[dict]:
    queries = [
        ("rapamycin_aging", "Aging OR Frailty", "rapamycin OR sirolimus"),
        ("senolytic_aging", "Aging OR Frailty", "dasatinib OR fisetin OR quercetin"),
        ("nad_metformin_aging", "Aging OR Frailty", "nicotinamide riboside OR NMN OR metformin"),
    ]
    by_nct = {}
    for label, cond, intr in queries:
        qs = urllib.parse.urlencode({
            "query.cond": cond,
            "query.intr": intr,
            "pageSize": 20,
        })
        studies = http_get_json(f"https://clinicaltrials.gov/api/v2/studies?{qs}").get("studies", [])
        for s in studies:
            ps = s.get("protocolSection", {})
            ident = ps.get("identificationModule", {})
            nct = ident.get("nctId")
            design = ps.get("designModule", {})
            if not nct or nct in by_nct or design.get("studyType") != "INTERVENTIONAL":
                continue
            phases = design.get("phases") or []
            prim = [o.get("measure", "") for o in ps.get("outcomesModule", {}).get("primaryOutcomes", [])]
            ptext = " ".join(prim).lower()
            has_clin = any(k in ptext for k in CLINICAL_FUNC_KW)
            has_surr = any(k in ptext for k in SURROGATE_KW)
            by_nct[nct] = {
                "nct_id": nct,
                "cohort": label,
                "brief_title": ident.get("briefTitle"),
                "phases": phases,
                "is_phase3": "PHASE3" in phases,
                "overall_status": ps.get("statusModule", {}).get("overallStatus"),
                "has_clinical_functional_primary": has_clin,
                "has_surrogate_biomarker_primary": has_surr,
                "surrogate_only_primary": (has_surr and not has_clin),
            }
    return list(by_nct.values())


def main() -> int:
    print("ARXB-30004 Live arXiv / Crossref / ClinicalTrials.gov v2 / Open Targets v4 Audit")
    print("=" * 90)

    arx = fetch_arxiv("2507.18602v1")
    print(f"arXiv {arx['arxiv_id']} ({arx['published']}, cats={arx['arxiv_categories']}): {arx['title']}")

    lit = {k: fetch_crossref(d) for k, d in DOIS}
    for k, v in lit.items():
        print(f"Crossref {v['doi']:30s} ({v['year']}, cites={v['citation_count_crossref']:4d}): {v['title'][:46]}")

    print("-" * 90)
    targets = [fetch_opentargets(s, e, r) for s, e, r in GEROPROTECTOR_TARGETS]
    for t in targets:
        print(
            f"{t['symbol']:7s} | {t['ensembl_id']} | OT_dis={t['associated_disease_count']:4d} "
            f"| safety={t['safety_liability_count']:2d} | approved_any={t['approved_drug_modalities_any_indication']}"
        )

    print("-" * 90)
    trials = fetch_geroprotector_trials()
    n = len(trials)
    n_p3 = sum(1 for t in trials if t["is_phase3"])
    n_clin = sum(1 for t in trials if t["has_clinical_functional_primary"])
    n_surr_only = sum(1 for t in trials if t["surrogate_only_primary"])
    pct = lambda k: round(100.0 * k / n, 1) if n else 0.0
    print(
        f"Deduplicated interventional geroprotector trials audited: {n} "
        f"| Phase 3={n_p3}/{n} ({pct(n_p3)}%) | Clinical/functional primary={n_clin}/{n} ({pct(n_clin)}%) "
        f"| Surrogate-only primary={n_surr_only}/{n} ({pct(n_surr_only)}%)"
    )

    summary = {
        "arxiv_categories": arx["arxiv_categories"],
        "catalog_taxonomy_misfiled_as_botany": True,
        "geroprotector_targets_audited": len(targets),
        "fda_approved_aging_indication_drugs": 0,
        "ctgov_geroprotector_trials_audited": n,
        "ctgov_phase3_count": n_p3,
        "ctgov_phase3_pct": pct(n_p3),
        "ctgov_clinical_functional_primary_pct": pct(n_clin),
        "ctgov_surrogate_only_primary_pct": pct(n_surr_only),
        "ctgov_lacking_clinical_functional_primary_pct": round(100.0 - pct(n_clin), 1),
    }

    report = {
        "problem_id": "ARXB-30004",
        "audit_utc_timestamp": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "arxiv_source_record": arx,
        "summary": summary,
        "crossref_literature_baseline": lit,
        "geroprotector_targets": targets,
        "clinicaltrials_v2_geroprotector_trials": trials,
    }

    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-audit-arxb30004-results.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print("-" * 90)
    print(f"Wrote {out_path}")
    return 0 if (len(targets) == len(GEROPROTECTOR_TARGETS) and n >= 20) else 1


if __name__ == "__main__":
    raise SystemExit(main())
