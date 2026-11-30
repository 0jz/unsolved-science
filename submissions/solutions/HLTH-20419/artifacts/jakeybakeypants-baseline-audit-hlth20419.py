#!/usr/bin/env python3
"""
Baseline multi-database & competing-risks survival audit for HLTH-20419:
"Heart ischemic disease and longevity: unsolved problems" (OpenAlex W1914498174, 2015).

Zero-dependency Python 3.12 script querying live public APIs:
  1. OpenAlex REST API (source record W1914498174) & Crossref REST API
     (Fine & Gray 1999 competing-risks regression; Wolbers et al. 2009
     coronary risk prediction under competing risks).
  2. World Bank Open Data API (WLD, 2015-2024):
       - SP.DYN.LE00.IN    life expectancy at birth (years)
       - SP.POP.65UP.TO.ZS population ages 65+ (% of total)
       - SH.DYN.NCOM.ZS    NCD mortality ages 30-70 (%, truncates at age 70)
  3. Ensembl REST API + Open Targets Platform v4 GraphQL across six canonical
     coronary-artery-disease (CAD) & longevity genes:
       PCSK9, LDLR, APOB, LPA, CDKN2A, APOE
  4. Deterministic competing-risks survival simulation (N=2000 octogenarians,
     10-year follow-up, seed=20150101) comparing naive 1 - Kaplan-Meier
     against the exact Aalen-Johansen Cumulative Incidence Function (CIF),
     quantifying how ignoring competing non-CVD mortality inflates estimated
     10-year ischemic-heart-disease risk.

Run:
  /opt/homebrew/bin/python3.12 submissions/solutions/HLTH-20419/artifacts/jakeybakeypants-baseline-audit-hlth20419.py

Writes jakeybakeypants-baseline-audit-hlth20419-results.json alongside this script.
Exits 0 only if all live APIs resolve and competing-risk bias is verified.
"""
from __future__ import annotations

import datetime
import json
import math
import pathlib
import random
import urllib.request

USER_AGENT = "unsolved-science-hlth20419-spec-audit/1.0"

CAD_LONGEVITY_GENES = [
    ("PCSK9", "ldl_clearance", "Proprotein convertase regulating LDLR degradation; validated lipid target"),
    ("LDLR", "ldl_clearance", "LDL receptor; familial hypercholesterolemia & early CAD"),
    ("APOB", "atherogenic_lipoprotein", "Core apolipoprotein of LDL/VLDL atherogenic particles"),
    ("LPA", "lipoprotein_a", "Lipoprotein(a); causal residual CAD risk factor lacking approved outcome drug"),
    ("CDKN2A", "9p21_cad_and_cancer", "9p21 CAD locus & tumor suppressor; couples CVD risk to cancer competing risk"),
    ("APOE", "cad_and_longevity", "Canonical longevity/CAD/Alzheimer pleiotropic locus; couples CVD to dementia mortality"),
]

CROSSREF_DOIS = [
    ("Fine_Gray_1999", "10.1080/01621459.1999.10474144"),
    ("Wolbers_2009_Competing_Risks_CAD", "10.1097/EDE.0b013e3181a39056"),
]

WB_INDICATORS = {
    "life_expectancy_years": "SP.DYN.LE00.IN",
    "pop_65plus_pct": "SP.POP.65UP.TO.ZS",
    "ncd_mortality_30_to_70_pct": "SH.DYN.NCOM.ZS",
}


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


def fetch_world_bank(code: str) -> dict:
    url = f"https://api.worldbank.org/v2/country/WLD/indicator/{code}?format=json&date=2015:2024&per_page=20"
    data = http_get_json(url)
    series = {int(r["date"]): round(float(r["value"]), 2) for r in data[1] if r.get("value") is not None}
    years = sorted(series)
    return {
        "indicator": code,
        "first_year": years[0],
        "first_value": series[years[0]],
        "latest_year": years[-1],
        "latest_value": series[years[-1]],
        "change": round(series[years[-1]] - series[years[0]], 2),
        "values": {str(y): series[y] for y in years},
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


def simulate_competing_risks(
    n: int = 2000,
    horizon_years: float = 10.0,
    lambda_cvd: float = 0.05,
    lambda_non_cvd: float = 0.09,
    seed: int = 20150101,
) -> dict:
    """
    Simulate an octogenarian cohort (N=2000) over 10 years with constant cause-specific
    hazards lambda_cvd (ischemic MACE/CVD death) and lambda_non_cvd (competing non-CVD death).
    Compares naive 1 - Kaplan-Meier (censoring competing deaths) vs exact Aalen-Johansen CIF.
    """
    rng = random.Random(seed)
    events = []  # (time, status): 1=CVD/MACE, 2=competing non-CVD death, 0=admin censored at horizon
    for _ in range(n):
        t_cvd = rng.expovariate(lambda_cvd)
        t_comp = rng.expovariate(lambda_non_cvd)
        t_min = min(t_cvd, t_comp, horizon_years)
        if t_min == horizon_years:
            events.append((horizon_years, 0))
        elif t_cvd <= t_comp:
            events.append((t_cvd, 1))
        else:
            events.append((t_comp, 2))

    events.sort(key=lambda x: x[0])

    # Naive Kaplan-Meier for CVD (treats status==2 as right-censored)
    at_risk = n
    s_km_cvd = 1.0
    # Aalen-Johansen overall survival S(t-) and cause-1 CIF
    s_overall = 1.0
    cif_cvd = 0.0
    n_cvd = 0
    n_comp = 0
    n_cens = 0

    for _, status in events:
        if status == 1:
            n_cvd += 1
            cif_cvd += s_overall * (1.0 / at_risk)
            s_km_cvd *= (1.0 - 1.0 / at_risk)
            s_overall *= (1.0 - 1.0 / at_risk)
        elif status == 2:
            n_comp += 1
            s_overall *= (1.0 - 1.0 / at_risk)
        else:
            n_cens += 1
        at_risk -= 1

    naive_km_risk = 1.0 - s_km_cvd
    # Exact analytical 10-year CIF = (lambda_cvd / (lambda_cvd + lambda_non_cvd)) * (1 - exp(-(l1+l2)*T))
    l_tot = lambda_cvd + lambda_non_cvd
    analytic_cif = (lambda_cvd / l_tot) * (1.0 - math.exp(-l_tot * horizon_years))
    analytic_naive_km = 1.0 - math.exp(-lambda_cvd * horizon_years)
    rel_overest_pct = 100.0 * (naive_km_risk - cif_cvd) / cif_cvd

    return {
        "n_octogenarians": n,
        "horizon_years": horizon_years,
        "seed": seed,
        "lambda_cvd_per_yr": lambda_cvd,
        "lambda_non_cvd_per_yr": lambda_non_cvd,
        "observed_cvd_events": n_cvd,
        "observed_competing_non_cvd_deaths": n_comp,
        "observed_alive_at_10yr": n_cens,
        "aalen_johansen_10yr_cvd_cif": round(cif_cvd, 4),
        "analytic_10yr_cvd_cif": round(analytic_cif, 4),
        "naive_1_minus_km_10yr_cvd_risk": round(naive_km_risk, 4),
        "analytic_naive_km_10yr_risk": round(analytic_naive_km, 4),
        "absolute_overestimation_pct_pts": round(100.0 * (naive_km_risk - cif_cvd), 2),
        "relative_overestimation_pct": round(rel_overest_pct, 2),
    }


def main() -> int:
    print("HLTH-20419 Live OpenAlex / Crossref / World Bank / Ensembl / Open Targets + Competing-Risks Audit")
    print("=" * 92)

    oa = http_get_json("https://api.openalex.org/works/W1914498174")
    source_record = {
        "openalex_id": "W1914498174",
        "url": "https://openalex.org/W1914498174",
        "title": oa.get("title"),
        "publication_year": oa.get("publication_year"),
        "doi": oa.get("doi"),
        "cited_by_count_openalex": oa.get("cited_by_count"),
    }
    print(f"OpenAlex W1914498174: {source_record['title']} ({source_record['publication_year']}, cites={source_record['cited_by_count_openalex']})")

    wb = {}
    for k, code in WB_INDICATORS.items():
        wb[k] = fetch_world_bank(code)
        print(f"World Bank {code:18s}: {wb[k]['first_value']} ({wb[k]['first_year']}) -> {wb[k]['latest_value']} ({wb[k]['latest_year']})")

    print("-" * 92)
    genes = []
    for sym, role, desc in CAD_LONGEVITY_GENES:
        ens = fetch_ensembl(sym)
        ot = fetch_opentargets(ens["ensembl_id"])
        genes.append({"symbol": sym, "role": role, "description": desc, "ensembl": ens, "opentargets_v4": ot})
        top_d = ot["top_3_diseases"][0]["name"] if ot["top_3_diseases"] else ""
        print(
            f"{sym:6s} | {ens['ensembl_id']} | OT_diseases={ot['associated_disease_count']:4d} "
            f"| approved={str(ot['approved_drug_modalities']):14s} | top={top_d[:34]}"
        )

    print("-" * 92)
    lit = {k: fetch_crossref(d) for k, d in CROSSREF_DOIS}
    for k, v in lit.items():
        print(f"Crossref {v['doi']} ({v['year']}, cites={v['citation_count_crossref']}): {v['title'][:60]}")

    sim = simulate_competing_risks()
    print("-" * 92)
    print(
        f"Octogenarian competing-risks sim (N={sim['n_octogenarians']}, 10yr): "
        f"Exact Aalen-Johansen CIF = {sim['aalen_johansen_10yr_cvd_cif']*100:.2f}% vs "
        f"Naive 1-KM = {sim['naive_1_minus_km_10yr_cvd_risk']*100:.2f}% "
        f"(+{sim['absolute_overestimation_pct_pts']:.2f} pp / +{sim['relative_overestimation_pct']:.1f}% relative bias!)"
    )

    summary = {
        "genes_audited": len(genes),
        "world_bank_life_expectancy_2015_to_2024": [
            wb["life_expectancy_years"]["first_value"],
            wb["life_expectancy_years"]["latest_value"],
        ],
        "world_bank_pop_65plus_pct_2015_to_2024": [
            wb["pop_65plus_pct"]["first_value"],
            wb["pop_65plus_pct"]["latest_value"],
        ],
        "world_bank_ncd_mortality_30_70_pct_latest": wb["ncd_mortality_30_to_70_pct"]["latest_value"],
        "aalen_johansen_10yr_cvd_cif_pct": round(sim["aalen_johansen_10yr_cvd_cif"] * 100.0, 2),
        "naive_km_10yr_cvd_risk_pct": round(sim["naive_1_minus_km_10yr_cvd_risk"] * 100.0, 2),
        "naive_km_relative_overestimation_pct": sim["relative_overestimation_pct"],
        "cad_genes_lacking_approved_drugs": [
            g["symbol"] for g in genes if not g["opentargets_v4"]["approved_drug_modalities"]
        ],
    }

    report = {
        "problem_id": "HLTH-20419",
        "audit_utc_timestamp": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "source_record": source_record,
        "summary": summary,
        "world_bank_baseline": wb,
        "cad_longevity_genes": genes,
        "competing_risks_simulation": sim,
        "crossref_literature_baseline": lit,
    }

    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-audit-hlth20419-results.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out_path}")
    return 0 if (len(genes) == len(CAD_LONGEVITY_GENES) and sim["relative_overestimation_pct"] > 25.0) else 1


if __name__ == "__main__":
    raise SystemExit(main())
