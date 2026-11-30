#!/usr/bin/env python3
"""Reproducible spec audit script for HLTH-20126 (Python 3.10+ stdlib only).

Audits:
1. Primary paper provenance, JATS editorial classification, OpenAlex taxonomy
   narrowing, and exact 15-priority umbrella count via Crossref, OpenAlex, and
   Europe PMC full-text JATS XML (doi:10.3389/fneur.2022.1052137 / PMC9663922).
2. Live ClinicalTrials.gov v2 REST API audit quantifying the clinical-endpoint
   and duration gap across neurogenic orthostatic hypotension (nOH), pressor
   trials (midodrine/droxidopa/fludrocortisone), supine hypertension, and
   related autonomic disorders (POTS, diabetic autonomic neuropathy).
3. Deterministic clinical-endpoint loophole check (seed 20126, pure stdlib):
   demonstrates how a naive short-term (2-week) daytime clinic standing-SBP
   benchmark is reward-hacked by unconstrained pressor/high-sodium escalation
   that masks nocturnal supine hypertension (>=160 mmHg on 24-h ABPM),
   nocturnal pressure natriuresis, and 24-month cardiovascular/renal
   target-organ damage, and how omitting the neurogenic baroreflex filter
   (deltaHR/deltaSBP < 0.5 bpm/mmHg) further dilutes observed nocturnal harm.
"""
from __future__ import annotations

import datetime
import json
import math
import random
import re
import statistics
import sys
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from collections import Counter

DOI = "10.3389/fneur.2022.1052137"
PMCID = "PMC9663922"
HEADERS = {"User-Agent": "unsolved-science-spec-audit/1.0 (HLTH-20126)"}

LONG_TERM_PATTERN = (
    r"(\b[1-9]\d*\s*year"
    r"|\b([6-9]|[1-9]\d)\s*month"
    r"|\b(2[4-9]|[3-9]\d|\d{3})\s*week"
    r"|\bweek\s*(?:2[4-9]|[3-9]\d|\d{3})"
    r"|\bmonth\s*(?:[6-9]|[1-9]\d))"
)


def fetch_text(url: str, timeout: int = 30) -> str:
    req = urllib.request.Request(url, headers=HEADERS)
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return resp.read().decode("utf-8")


def fetch_jats_xml() -> tuple[str, str]:
    sources = [
        (
            "ncbi_pmc_efetch",
            f"https://eutils.ncbi.nlm.nih.gov/entrez/eutils/efetch.fcgi?db=pmc&id={PMCID.removeprefix('PMC')}&retmode=xml",
        ),
        (
            "europepmc_fulltext",
            f"https://www.ebi.ac.uk/europepmc/webservices/rest/{PMCID}/fullTextXML",
        ),
    ]
    last_err: Exception | None = None
    for name, url in sources:
        try:
            return name, fetch_text(url, timeout=30)
        except Exception as exc:  # noqa: BLE001
            last_err = exc
    raise RuntimeError(f"Failed to fetch JATS XML for {PMCID}: {last_err}")


def fetch_json(url: str) -> dict:
    return json.loads(fetch_text(url))


def _flat_text(el: ET.Element | None) -> str:
    if el is None:
        return ""
    return " ".join("".join(el.itertext()).split())


def audit_provenance() -> dict:
    cr = fetch_json(f"https://api.crossref.org/works/{urllib.parse.quote(DOI)}")["message"]
    oa = fetch_json(f"https://api.openalex.org/works/https://doi.org/{DOI}")
    jats_source, jats_xml = fetch_jats_xml()
    parsed = ET.fromstring(jats_xml)
    root = parsed.find(".//article") if parsed.tag != "article" else parsed
    if root is None:
        root = parsed

    authors = [
        f"{a.get('given', '')} {a.get('family', '')}".strip()
        for a in cr.get("author", [])
    ]
    primary_topic = oa.get("primary_topic") or {}

    section_bullet_counts: dict[str, int] = {}
    for sec in root.findall(".//body//sec"):
        title = _flat_text(sec.find("title"))
        items = sec.findall("./list/list-item")
        if title and items:
            section_bullet_counts[title] = len(items)

    pmid = None
    for aid in root.findall(".//article-meta//article-id"):
        if aid.attrib.get("pub-id-type") == "pmid":
            pmid = (aid.text or "").strip()

    affiliations = [
        _flat_text(aff) for aff in root.findall(".//article-meta//aff")
    ]
    ref_count = len(root.findall(".//ref-list/ref"))

    return {
        "doi": DOI,
        "pmcid": PMCID,
        "pmid": pmid,
        "title": (cr.get("title") or [None])[0],
        "authors": authors,
        "affiliations": affiliations,
        "journal": (cr.get("container-title") or [None])[0],
        "volume": cr.get("volume"),
        "article_number": cr.get("article-number"),
        "published_date_parts": (cr.get("published") or cr.get("issued") or {}).get(
            "date-parts"
        ),
        "jats_source": jats_source,
        "jats_article_type": root.attrib.get("article-type"),
        "crossref_type": cr.get("type"),
        "crossref_citations": cr.get("is-referenced-by-count"),
        "openalex_id": oa.get("id"),
        "openalex_type": oa.get("type"),
        "openalex_cited_by_count": oa.get("cited_by_count"),
        "openalex_primary_topic_id": (primary_topic.get("id") or "").rsplit("/", 1)[-1],
        "openalex_primary_topic_name": primary_topic.get("display_name"),
        "openalex_primary_topic_score": round(float(primary_topic.get("score") or 0.0), 4),
        "openalex_primary_subfield": (primary_topic.get("subfield") or {}).get(
            "display_name"
        ),
        "section_bullet_counts": section_bullet_counts,
        "looking_forward_distinct_priorities": section_bullet_counts.get(
            "Looking forward", 0
        ),
        "reference_count": ref_count,
    }


def query_ctgov(cond: str, term: str = "") -> dict:
    url = (
        "https://clinicaltrials.gov/api/v2/studies?query.cond="
        + urllib.parse.quote(cond)
    )
    if term:
        url += "&query.term=" + urllib.parse.quote(term)
    url += "&pageSize=100&countTotal=true"
    data = fetch_json(url)
    studies = data.get("studies", [])

    status_counts: Counter[str] = Counter()
    study_types: Counter[str] = Counter()
    allocations: Counter[str] = Counter()
    posted_results = 0
    long_term_primary_ge_6m = 0
    randomized_long_term_ge_6m = 0
    supine_in_primary = 0
    supine_in_any_outcome = 0
    abpm_or_nocturnal_in_any_outcome = 0
    target_organ_in_any_outcome = 0

    for s in studies:
        ps = s.get("protocolSection", {})
        status = ps.get("statusModule", {}).get("overallStatus", "UNKNOWN")
        dm = ps.get("designModule", {})
        stype = dm.get("studyType", "UNKNOWN")
        alloc = dm.get("designInfo", {}).get("allocation", "NONE")
        status_counts[status] += 1
        study_types[stype] += 1
        allocations[alloc] += 1
        if s.get("hasResults"):
            posted_results += 1

        om = ps.get("outcomesModule", {})
        prim = om.get("primaryOutcomes", [])
        prim_text = json.dumps(prim).lower()
        all_text = json.dumps(om).lower()
        tfs = " | ".join(o.get("timeFrame", "") for o in prim)

        is_long = bool(re.search(LONG_TERM_PATTERN, tfs, re.IGNORECASE))
        if is_long:
            long_term_primary_ge_6m += 1
            if alloc == "RANDOMIZED":
                randomized_long_term_ge_6m += 1
        if "supine" in prim_text:
            supine_in_primary += 1
        if "supine" in all_text:
            supine_in_any_outcome += 1
        if any(k in all_text for k in ("ambulatory", "24-hour", "24 hour", "nocturnal")):
            abpm_or_nocturnal_in_any_outcome += 1
        if any(
            k in all_text
            for k in (
                "left ventricular",
                "lvh",
                "stroke",
                "renal",
                "egfr",
                "mace",
                "myocardial",
                "cardiovascular death",
                "proteinuria",
                "albuminuria",
                "end-organ",
                "target organ",
            )
        ):
            target_organ_in_any_outcome += 1

    return {
        "cond": cond,
        "term": term or None,
        "total_count": data.get("totalCount", len(studies)),
        "fetched": len(studies),
        "studies_with_posted_results_in_page": posted_results,
        "study_types": dict(sorted(study_types.items())),
        "allocations": dict(sorted(allocations.items())),
        "status_counts": dict(sorted(status_counts.items())),
        "long_term_primary_ge_6m_in_page": long_term_primary_ge_6m,
        "randomized_long_term_primary_ge_6m_in_page": randomized_long_term_ge_6m,
        "supine_in_primary_in_page": supine_in_primary,
        "supine_in_any_outcome_in_page": supine_in_any_outcome,
        "abpm_or_nocturnal_in_any_outcome_in_page": abpm_or_nocturnal_in_any_outcome,
        "target_organ_in_any_outcome_in_page": target_organ_in_any_outcome,
    }


def _sigmoid(x: float) -> float:
    return 1.0 / (1.0 + math.exp(-x))


def deterministic_supine_hypertension_loophole_check(seed: int = 20126) -> dict:
    """Demonstrate two clinical-endpoint loopholes in nOH treatment benchmarks.

    Part A (N=400 confirmed nOH patients, deltaHR/deltaSBP < 0.5 bpm/mmHg,
    randomized 1:1 to Unconstrained Pressor/High-Sodium Escalation vs
    Chronobiologic Balanced Protocol):
      - Unconstrained pressor/high-sodium escalation maximizes 2-week daytime
        clinic standing SBP (+14.0 mmHg vs +11.0 mmHg) and therefore wins any
        short-term standing-BP-only leaderboard.
      - However, without late-day pressor cutoffs, head-of-bed elevation, or
        nocturnal supine hypertension control, 24-h ABPM nocturnal supine SBP
        surges into severe supine hypertension (>=160 mmHg), driving nocturnal
        pressure natriuresis (worsening early-morning waking standing SBP) and
        elevating 24-month cardiovascular/renal target-organ composite risk
        (LVH, >=20% eGFR decline/albuminuria, stroke, MI, or CV death).

    Part B (Cohort-dilution loophole, N=400 unstratified OH cohort with 40%
    non-neurogenic OH patients having preserved baroreflex deltaHR/deltaSBP >= 0.5):
      - Omitting the Norcliffe-Kaufmann (2018) bedside neurogenic ratio
        artificially deflates severe nocturnal SH incidence in pooled results,
        masking baroreflex-failure risk in true nOH patients.
    """
    rng = random.Random(seed)
    n_per_arm = 200

    def sim_arm(arm: str) -> dict:
        w2_day_stand_deltas: list[float] = []
        w2_clinic_supine_sbp: list[float] = []
        abpm_nocturnal_supine_sbp: list[float] = []
        morning_stand_deltas: list[float] = []
        severe_nocturnal_sh = 0
        organ_events_24m = 0

        for _ in range(n_per_arm):
            base_supine = rng.gauss(148.0, 12.0)
            base_drop = rng.gauss(34.0, 7.0)
            base_stand = base_supine - base_drop

            if arm == "unconstrained_pressor_escalation":
                day_stand_gain = rng.gauss(14.0, 5.0)
                clinic_supine_delta = rng.gauss(7.5, 4.5)
                nocturnal_supine_delta = rng.gauss(23.0, 7.0)
                natriuresis_penalty = rng.gauss(7.5, 3.0)
            else:
                day_stand_gain = rng.gauss(11.0, 4.5)
                clinic_supine_delta = rng.gauss(1.5, 4.0)
                nocturnal_supine_delta = rng.gauss(-4.0, 6.0)
                natriuresis_penalty = rng.gauss(1.0, 2.0)

            clinic_sup = base_supine + clinic_supine_delta
            noct_sup = base_supine + nocturnal_supine_delta
            # Early-morning waking standing SBP reflects pressor washout minus
            # overnight pressure-natriuresis volume loss.
            morning_stand_gain = 0.65 * day_stand_gain - natriuresis_penalty

            # 24-month CV/renal target-organ composite hazard driven by
            # chronic nocturnal supine SBP load and residual severe hypoperfusion.
            sh_excess = max(0.0, noct_sup - 140.0)
            low_stand_excess = max(0.0, 95.0 - (base_stand + morning_stand_gain))
            logit = -2.05 + 0.045 * sh_excess + 0.025 * low_stand_excess
            p_event = _sigmoid(logit)

            w2_day_stand_deltas.append(day_stand_gain)
            w2_clinic_supine_sbp.append(clinic_sup)
            abpm_nocturnal_supine_sbp.append(noct_sup)
            morning_stand_deltas.append(morning_stand_gain)
            if noct_sup >= 160.0:
                severe_nocturnal_sh += 1
            if rng.random() < p_event:
                organ_events_24m += 1

        return {
            "n": n_per_arm,
            "mean_2wk_daytime_standing_sbp_gain_mmhg": round(
                statistics.mean(w2_day_stand_deltas), 2
            ),
            "mean_2wk_daytime_clinic_supine_sbp_mmhg": round(
                statistics.mean(w2_clinic_supine_sbp), 2
            ),
            "mean_24h_abpm_nocturnal_supine_sbp_mmhg": round(
                statistics.mean(abpm_nocturnal_supine_sbp), 2
            ),
            "severe_nocturnal_sh_ge_160_rate": round(
                severe_nocturnal_sh / n_per_arm, 4
            ),
            "mean_early_morning_standing_sbp_gain_mmhg": round(
                statistics.mean(morning_stand_deltas), 2
            ),
            "target_organ_mace_24m_rate": round(organ_events_24m / n_per_arm, 4),
        }

    unconstrained = sim_arm("unconstrained_pressor_escalation")
    balanced = sim_arm("chronobiologic_balanced_protocol")

    # Part B: Cohort-dilution check (40% non-neurogenic OH mixed in under unconstrained escalation)
    n_mixed = 400
    n_non_neurogenic = int(0.40 * n_mixed)
    n_true_noh = n_mixed - n_non_neurogenic
    sh_true_noh = 0
    sh_non_neuro = 0
    for _ in range(n_true_noh):
        if rng.gauss(148.0, 12.0) + rng.gauss(23.0, 7.0) >= 160.0:
            sh_true_noh += 1
    for _ in range(n_non_neurogenic):
        # Preserved baroreflex buffers supine pressor surge.
        if rng.gauss(124.0, 10.0) + rng.gauss(6.0, 5.0) >= 160.0:
            sh_non_neuro += 1

    return {
        "seed": seed,
        "confirmed_noh_rct_n400": {
            "unconstrained_pressor_escalation": unconstrained,
            "chronobiologic_balanced_protocol": balanced,
            "naive_2wk_daytime_standing_sbp_advantage_unconstrained_mmhg": round(
                unconstrained["mean_2wk_daytime_standing_sbp_gain_mmhg"]
                - balanced["mean_2wk_daytime_standing_sbp_gain_mmhg"],
                2,
            ),
            "hidden_nocturnal_supine_sbp_excess_unconstrained_mmhg": round(
                unconstrained["mean_24h_abpm_nocturnal_supine_sbp_mmhg"]
                - balanced["mean_24h_abpm_nocturnal_supine_sbp_mmhg"],
                2,
            ),
            "early_morning_standing_sbp_penalty_unconstrained_mmhg": round(
                unconstrained["mean_early_morning_standing_sbp_gain_mmhg"]
                - balanced["mean_early_morning_standing_sbp_gain_mmhg"],
                2,
            ),
            "target_organ_mace_24m_risk_diff_unconstrained_minus_balanced": round(
                unconstrained["target_organ_mace_24m_rate"]
                - balanced["target_organ_mace_24m_rate"],
                4,
            ),
        },
        "cohort_dilution_check_n400": {
            "non_neurogenic_fraction": 0.40,
            "true_noh_severe_nocturnal_sh_rate": round(sh_true_noh / n_true_noh, 4),
            "non_neurogenic_oh_severe_nocturnal_sh_rate": round(
                sh_non_neuro / n_non_neurogenic, 4
            ),
            "unstratified_pooled_severe_nocturnal_sh_rate": round(
                (sh_true_noh + sh_non_neuro) / n_mixed, 4
            ),
        },
    }


def main() -> int:
    report = {
        "problem_id": "HLTH-20126",
        "audited_utc": datetime.datetime.now(datetime.timezone.utc).strftime(
            "%Y-%m-%dT%H:%M:%SZ"
        ),
        "provenance": audit_provenance(),
        "clinicaltrials_v2_audit": {
            "noh_all": query_ctgov("neurogenic orthostatic hypotension"),
            "noh_pressors_or_fludrocortisone": query_ctgov(
                "neurogenic orthostatic hypotension",
                "midodrine OR droxidopa OR fludrocortisone",
            ),
            "noh_with_supine_hypertension": query_ctgov(
                "neurogenic orthostatic hypotension", "supine hypertension"
            ),
            "oh_with_supine_hypertension": query_ctgov(
                "orthostatic hypotension", "supine hypertension"
            ),
            "pots_all": query_ctgov("postural orthostatic tachycardia syndrome"),
            "diabetic_autonomic_neuropathy": query_ctgov(
                "autonomic neuropathy", "diabetic"
            ),
        },
        "loophole_simulation": deterministic_supine_hypertension_loophole_check(20126),
    }
    json.dump(report, sys.stdout, indent=2)
    sys.stdout.write("\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
