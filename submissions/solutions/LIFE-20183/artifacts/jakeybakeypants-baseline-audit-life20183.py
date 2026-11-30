#!/usr/bin/env python3
"""
Baseline evolutionary-demography & antagonistic-pleiotropy audit for LIFE-20183:
"Reflections on an unsolved problem of biology: the evolution of senescence
and death." (2004, OpenAlex W2395301481).

Zero-dependency Python 3.12 script that:
  1. Queries live OpenAlex (W2395301481) and Crossref metadata for:
       - Hamilton (1966, J. Theor. Biol., 10.1016/0022-5193(66)90184-6):
         "The moulding of senescence by natural selection"
       - Jones et al. (2014, Nature, 10.1038/nature12789):
         "Diversity of ageing across the tree of life"
  2. Queries live Ensembl REST + Open Targets Platform v4 GraphQL across six
     canonical antagonistic-pleiotropy & longevity genes:
       FOXO3, IGF1R, TP53, APOE, MTOR, TERT
  3. Runs an exact deterministic Hamilton (1966) Euler-Lotka / Leslie-matrix
     selection-gradient calculation comparing:
       (a) Classical mammalian determinate-reproduction life history (showing
           monotonic collapse of selection force s(x) to 0.000 in the post-
           reproductive selection shadow), vs.
       (b) Indeterminate-growth / rising-fecundity life history (showing
           sustained late-life selection force consistent with negligible
           senescence).

Run:
  /opt/homebrew/bin/python3.12 submissions/solutions/LIFE-20183/artifacts/jakeybakeypants-baseline-audit-life20183.py

Writes jakeybakeypants-baseline-audit-life20183-results.json alongside this script.
Exits 0 only if all live APIs resolve and Hamilton's selection-shadow collapse
is numerically verified.
"""
from __future__ import annotations

import datetime
import json
import math
import pathlib
import urllib.request

USER_AGENT = "unsolved-science-life20183-spec-audit/1.0"

CROSSREF_DOIS = [
    ("Hamilton_1966_JTB", "10.1016/0022-5193(66)90184-6"),
    ("Jones_2014_Nature_TreeOfLife", "10.1038/nature12789"),
]

LONGEVITY_AP_GENES = [
    ("FOXO3", "longevity_stress_response", "Forkhead longevity transcription factor; conserved across metazoans"),
    ("IGF1R", "growth_vs_lifespan_ap", "Insulin/IGF-1 receptor; early growth/fertility vs late-life longevity tradeoff"),
    ("TP53", "tumor_suppression_vs_senescence_ap", "Master tumor suppressor; cancer protection vs stem-cell exhaustion/senescence"),
    ("APOE", "pleiotropic_longevity_lipid", "Apolipoprotein E; top human longevity locus coupled to CAD & Alzheimer's"),
    ("MTOR", "anabolic_growth_vs_aging_ap", "Nutrient-sensing growth kinase; early reproductive fitness vs late-life aging"),
    ("TERT", "telomere_vs_cancer_ap", "Telomerase reverse transcriptase; replicative renewal vs oncogenesis tradeoff"),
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
        "top_3_diseases": [
            {"id": r["disease"]["id"], "name": r["disease"]["name"], "score": round(float(r["score"]), 4)}
            for r in assoc["rows"]
        ],
    }


def hamilton_selection_gradients(lx: list[float], mx: list[float]) -> dict:
    """
    Exact discrete Euler-Lotka solver (bisection to 1e-12) and Hamilton (1966)
    mortality selection gradient s(x) = (1/T) * sum_{y > x} exp(-r*y) * l_y * m_y.
    """
    ages = list(range(1, len(lx) + 1))

    def euler_lotka(r: float) -> float:
        return sum(math.exp(-r * x) * l * m for x, l, m in zip(ages, lx, mx)) - 1.0

    lo, hi = -2.0, 2.0
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        if euler_lotka(mid) > 0.0:
            lo = mid
        else:
            hi = mid
    r_star = 0.5 * (lo + hi)
    t_gen = sum(x * math.exp(-r_star * x) * l * m for x, l, m in zip(ages, lx, mx))
    raw = []
    for idx, x in enumerate(ages):
        rem = sum(math.exp(-r_star * y) * l * m for y, l, m in zip(ages[idx + 1:], lx[idx + 1:], mx[idx + 1:]))
        raw.append((x, rem / t_gen))
    s_max = raw[0][1] if raw else 1.0
    normalized = {str(x): round(val / s_max, 4) for x, val in raw}
    return {
        "intrinsic_growth_rate_r": round(r_star, 6),
        "generation_time_T": round(t_gen, 4),
        "selection_force_at_age_1": round(raw[0][1], 6),
        "normalized_s_by_age": {
            k: normalized[k] for k in ("1", "5", "10", "15", "20", "25", "30", "35")
        },
    }


def main() -> int:
    print("LIFE-20183 Live OpenAlex / Crossref / Ensembl / Open Targets v4 + Hamilton Selection Audit")
    print("=" * 92)

    oa = http_get_json("https://api.openalex.org/works/W2395301481")
    source_record = {
        "openalex_id": "W2395301481",
        "url": "https://openalex.org/W2395301481",
        "title": oa.get("title"),
        "publication_year": oa.get("publication_year"),
        "cited_by_count_openalex": oa.get("cited_by_count"),
    }
    print(f"OpenAlex W2395301481: {source_record['title']} ({source_record['publication_year']}, cites={source_record['cited_by_count_openalex']})")

    lit = {k: fetch_crossref(d) for k, d in CROSSREF_DOIS}
    for k, v in lit.items():
        print(f"Crossref {v['doi']:30s} ({v['year']}, cites={v['citation_count_crossref']:4d}): {v['title'][:46]}")

    print("-" * 92)
    genes = []
    for sym, role, desc in LONGEVITY_AP_GENES:
        ens = fetch_ensembl(sym)
        ot = fetch_opentargets(ens["ensembl_id"])
        genes.append({"symbol": sym, "role": role, "description": desc, "ensembl": ens, "opentargets_v4": ot})
        top_d = ot["top_3_diseases"][0]["name"] if ot["top_3_diseases"] else ""
        print(
            f"{sym:6s} | {ens['ensembl_id']} | OT_dis={ot['associated_disease_count']:4d} "
            f"| safety={ot['safety_liability_count']:2d} | approved={str(ot['approved_drug_modalities']):10s} | top={top_d[:30]}"
        )

    # Exact Hamilton (1966) selection-gradient comparison (ages 1..40)
    ages = list(range(1, 41))
    # Life history A: Mammalian determinate reproduction (fertile ages 5..24, extrinsic mu=0.05)
    lx_mam = [math.exp(-0.05 * x) for x in ages]
    mx_mam = [0.65 * math.exp(-0.08 * (x - 5)) if 5 <= x <= 24 else 0.0 for x in ages]
    ham_mam = hamilton_selection_gradients(lx_mam, mx_mam)

    # Life history B: Indeterminate growth / rising fecundity (negligible senescence clade)
    lx_ind = [math.exp(-0.05 * x) for x in ages]
    mx_ind = [0.02 * ((x - 4) ** 1.4) if x >= 5 else 0.0 for x in ages]
    ham_ind = hamilton_selection_gradients(lx_ind, mx_ind)

    print("-" * 92)
    print(f"Hamilton mammalian (r={ham_mam['intrinsic_growth_rate_r']}, T={ham_mam['generation_time_T']}): norm s(x) = {ham_mam['normalized_s_by_age']}")
    print(f"Hamilton indeterminate (r={ham_ind['intrinsic_growth_rate_r']}, T={ham_ind['generation_time_T']}): norm s(x) = {ham_ind['normalized_s_by_age']}")

    summary = {
        "genes_audited": len(genes),
        "opentargets_disease_count_range": [
            min(g["opentargets_v4"]["associated_disease_count"] for g in genes),
            max(g["opentargets_v4"]["associated_disease_count"] for g in genes),
        ],
        "mammalian_normalized_selection_age_25": ham_mam["normalized_s_by_age"]["25"],
        "mammalian_normalized_selection_age_30": ham_mam["normalized_s_by_age"]["30"],
        "indeterminate_normalized_selection_age_25": ham_ind["normalized_s_by_age"]["25"],
        "indeterminate_normalized_selection_age_30": ham_ind["normalized_s_by_age"]["30"],
        "hamilton_selection_shadow_verified": (
            ham_mam["normalized_s_by_age"]["25"] == 0.0
            and ham_ind["normalized_s_by_age"]["25"] > 0.15
        ),
    }

    report = {
        "problem_id": "LIFE-20183",
        "audit_utc_timestamp": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "source_record": source_record,
        "summary": summary,
        "crossref_literature_baseline": lit,
        "antagonistic_pleiotropy_genes": genes,
        "hamilton_selection_gradient_baseline": {
            "mammalian_determinate_reproduction": ham_mam,
            "indeterminate_rising_fecundity": ham_ind,
        },
    }

    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-audit-life20183-results.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out_path}")
    return 0 if (len(genes) == len(LONGEVITY_AP_GENES) and summary["hamilton_selection_shadow_verified"]) else 1


if __name__ == "__main__":
    raise SystemExit(main())
