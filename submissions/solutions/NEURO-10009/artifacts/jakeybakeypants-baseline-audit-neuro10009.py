#!/usr/bin/env python3
"""
Baseline clinical-neuroscience, statistical-specificity, and literature audit
for NEURO-10009:
"How can death be defined? Can consciousness exist after death?"
(Wikipedia — List of unsolved problems in neuroscience)

Standard-library-only Python 3.12 script that:
  1. Queries live Crossref REST API metadata for three landmark empirical
     papers framing operational biological/clinical death determination:
       - World Brain Death Project (Greer et al., JAMA 2020, 10.1001/jama.2020.11586)
       - DCD Autoresuscitation Study (Dhanani et al., NEJM 2021, 10.1056/NEJMoa2022713)
       - BrainEx Ischemia-Reperfusion Study (Vrselja et al., Nature 2019, 10.1038/s41586-019-1099-1)
  2. Queries live ClinicalTrials.gov REST API v2 across brain-death
     determination/ancillary-test trials, DCD autoresuscitation/NRP trials,
     and post-cardiac-arrest EEG neuroprognostication trials.
  3. Computes exact one-sided 95% Clopper-Pearson upper confidence bounds
     on false-positive death-declaration rates (p_upper = 1 - 0.05^(1/N))
     for 0/N observed false positives, proving why small single-center
     ancillary EEG/TCD/CTA studies (N=50 -> up to 5.8% FP rate at 95% CI;
     N=100 -> 2.95%) are catastrophically underpowered for a zero-false-
     positive clinical death criterion (requiring N >= 2,995 for <= 0.1% FP).

Run:
    python3 jakeybakeypants-baseline-audit-neuro10009.py

Writes jakeybakeypants-baseline-results-neuro10009.json next to this script.
Exits 0 only if all 3 Crossref DOIs and ClinicalTrials.gov queries succeed.
"""
from __future__ import annotations

from datetime import datetime, timezone
import json
import math
import pathlib
import urllib.parse
import urllib.request

LANDMARK_DOIS = [
    ("world_brain_death_project_2020", "10.1001/jama.2020.11586"),
    ("dcd_autoresuscitation_nejm_2021", "10.1056/NEJMoa2022713"),
    ("brainex_nature_2019", "10.1038/s41586-019-1099-1"),
]


def fetch_json(url: str) -> dict:
    req = urllib.request.Request(
        url,
        headers={
            "User-Agent": "unsolved-science-neuro10009-spec-audit/1.0 (mailto:audit@unsolvedscience.org)",
            "Accept": "application/json",
        },
    )
    with urllib.request.urlopen(req, timeout=30) as resp:
        return json.loads(resp.read().decode("utf-8"))


def fetch_crossref(doi: str) -> dict:
    msg = fetch_json(f"https://api.crossref.org/works/{doi}")["message"]
    pub = (
        msg.get("published-print")
        or msg.get("published-online")
        or msg.get("issued")
        or {}
    )
    year = (pub.get("date-parts") or [[None]])[0][0]
    return {
        "doi": doi,
        "title": (msg.get("title") or [""])[0],
        "journal": (msg.get("container-title") or [""])[0],
        "year": year,
        "cited_by_count": msg.get("is-referenced-by-count"),
    }


def ct_count(term: str) -> int:
    url = (
        "https://clinicaltrials.gov/api/v2/studies?query.term="
        + urllib.parse.quote(term)
        + "&pageSize=5&countTotal=true"
    )
    return int(fetch_json(url).get("totalCount", 0))


def clopper_pearson_zero_fp_upper95(n: int) -> float:
    """Exact one-sided 95% upper confidence bound when 0/n false positives are observed."""
    return 1.0 - (0.05 ** (1.0 / n))


def main() -> int:
    queried_at = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    literature = {key: fetch_crossref(doi) for key, doi in LANDMARK_DOIS}

    ct_bd = ct_count('"brain death" AND (determination OR diagnosis OR ancillary OR apnea OR TCD OR EEG)')
    ct_dcd = ct_count('("circulatory death" OR DCD) AND (autoresuscitation OR "normothermic regional perfusion" OR "cardiac arrest")')
    ct_eeg = ct_count('"cardiac arrest" AND EEG AND (neuroprognostication OR "irreversible" OR "brain death" OR "coma")')

    fp_bounds = {
        f"n_{n}": round(100.0 * clopper_pearson_zero_fp_upper95(n), 3)
        for n in (50, 100, 300, 1000, 2995)
    }
    n_req_01pct = math.ceil(math.log(0.05) / math.log(1.0 - 0.001))

    results = {
        "problem_id": "NEURO-10009",
        "audit_timestamp_utc": queried_at,
        "landmark_literature_crossref": literature,
        "clinicaltrials_death_determination": {
            "brain_death_determination_trials": ct_bd,
            "dcd_autoresuscitation_or_nrp_trials": ct_dcd,
            "cardiac_arrest_eeg_neuroprognostication_trials": ct_eeg,
        },
        "zero_fp_upper95_ci_pct_by_sample_size": fp_bounds,
        "required_n_for_fp_le_0_1_pct_at_95ci": n_req_01pct,
        "key_numbers": {
            "world_brain_death_project_2020_cites": literature["world_brain_death_project_2020"]["cited_by_count"],
            "dcd_autoresuscitation_nejm_2021_cites": literature["dcd_autoresuscitation_nejm_2021"]["cited_by_count"],
            "brainex_nature_2019_cites": literature["brainex_nature_2019"]["cited_by_count"],
            "ctgov_brain_death_determination_trials": ct_bd,
            "ctgov_dcd_autoresuscitation_nrp_trials": ct_dcd,
            "ctgov_cardiac_arrest_eeg_neuroprog_trials": ct_eeg,
            "zero_fp_upper95_at_n50_pct": fp_bounds["n_50"],
            "zero_fp_upper95_at_n100_pct": fp_bounds["n_100"],
            "required_n_for_fp_le_0_1_pct": n_req_01pct,
        },
        "audit_verdict": (
            "SPEC_UNFALSIFIABLE_AND_UNDERSPECIFIED: NEURO-10009 pairs a broad definitional "
            "question with an unfalsifiable metaphysical clause ('Can consciousness exist "
            "after death?') and has no verifier. Operationalizing clinical/biological death "
            "requires zero-false-positive specificity (<=0.1% FP at 95% CI demands N>="
            f"{n_req_01pct:,}, vs {fp_bounds['n_50']}% upper FP bound at N=50), confounder "
            "exclusion, and explicit separation of BD/DNC, DCD autoresuscitation, and "
            "ex-vivo ischemia-reperfusion cellular recovery (NEURO-10009-B1)."
        ),
    }

    print(f"NEURO-10009 Operational Death Determination Audit ({queried_at})")
    for k, ref in literature.items():
        print(f"  {k:32s} | {ref['journal']} ({ref['year']}) | cites={ref['cited_by_count']}")
    print(
        f"\n  ClinicalTrials.gov: BD_determination={ct_bd} | DCD_autoresuscitation/NRP={ct_dcd} | "
        f"cardiac_arrest_EEG_neuroprog={ct_eeg}"
    )
    print(
        f"  Exact 95% upper FP bound for 0/N false-positive death declarations: "
        f"N=50 -> {fp_bounds['n_50']}%, N=100 -> {fp_bounds['n_100']}%, "
        f"N={n_req_01pct} -> <=0.10%"
    )

    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-results-neuro10009.json"
    out_path.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"\nWrote {out_path}")

    ok = len(literature) == 3 and ct_bd > 50 and n_req_01pct == 2995
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
