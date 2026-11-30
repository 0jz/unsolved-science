#!/usr/bin/env python3
"""
Baseline literature, statistical-power, and confounder-shortcut audit for
HLTH-20068:
"An Overview of the ADReSS-M Signal Processing Grand Challenge on Multilingual
Alzheimer's Dementia Recognition Through Spontaneous Speech"
(Luz et al., IEEE Open J. Signal Process., 2024, doi:10.1109/ojsp.2024.3378595)

Standard-library-only Python 3.12 script that:
  1. Queries live Crossref REST API metadata for doi:10.1109/ojsp.2024.3378595.
  2. Computes exact Wilson 95% confidence intervals for ADReSS-M Greek test
     accuracies (N = 46: baseline 34/46 = 73.9% vs. top 40/46 = 87.0%),
     demonstrating overlapping CIs due to small test sample size.
  3. Runs two deterministic synthetic audits (ZERO true cognitive signal)
     proving how unstratified multilingual speech classifiers pass high
     accuracy thresholds via non-clinical shortcuts:
       (a) Age/education + recording-channel confounding: a classifier using
           only age/education and acoustic-channel features exceeds the 73.9%
           ADReSS-M baseline on a confounded cohort, then collapses to ~50%
           chance on a demographically and acoustically matched holdout.
       (b) Utterance-level speaker leakage: splitting multiple utterances per
           speaker across train/test yields >90% accuracy via speaker identity
           alone, collapsing to ~50% under strict speaker-disjoint evaluation.

Run:
    python3 jakeybakeypants-baseline-audit-hlth20068.py

Writes jakeybakeypants-baseline-results-hlth20068.json next to this script.
Exits 0 only if Crossref resolves and both shortcut loopholes are reproduced.
"""
from __future__ import annotations

from datetime import datetime, timezone
import json
import math
import pathlib
import random
import urllib.request

SOURCE_DOI = "10.1109/ojsp.2024.3378595"


def fetch_crossref(doi: str) -> dict:
    url = f"https://api.crossref.org/works/{doi}"
    req = urllib.request.Request(
        url,
        headers={
            "User-Agent": "unsolved-science-hlth20068-spec-audit/1.0 (mailto:audit@unsolvedscience.org)",
            "Accept": "application/json",
        },
    )
    with urllib.request.urlopen(req, timeout=25) as resp:
        msg = json.loads(resp.read().decode("utf-8"))["message"]
    pub = (
        msg.get("published-print")
        or msg.get("published-online")
        or msg.get("issued")
        or {}
    )
    year = (pub.get("date-parts") or [[None]])[0][0]
    authors = [
        f"{a.get('given', '')} {a.get('family', '')}".strip()
        for a in (msg.get("author") or [])
    ]
    return {
        "doi": doi,
        "title": (msg.get("title") or [""])[0],
        "journal": (msg.get("container-title") or [""])[0],
        "year": year,
        "authors": authors,
        "cited_by_count": msg.get("is-referenced-by-count"),
        "url": msg.get("URL") or f"https://doi.org/{doi}",
    }


def wilson_ci95(k: int, n: int) -> tuple[float, float]:
    """Exact Wilson score 95% confidence interval for binomial proportion k/n."""
    z = 1.959963984540054
    p = k / n
    denom = 1.0 + (z * z) / n
    center = (p + (z * z) / (2.0 * n)) / denom
    half = (z * math.sqrt((p * (1.0 - p) + (z * z) / (4.0 * n)) / n)) / denom
    return round(center - half, 4), round(center + half, 4)


def run_confounder_shortcut_audit(seed: int = 20261130) -> dict:
    """
    Deterministic simulation with ZERO cognitive signal:
    Each subject has (age_z, edu_z, channel_z, cog_noise_z).
    In the confounded split (train + confounded test), AD subjects are slightly
    older (+0.9 SD), have slightly fewer years of education (-0.6 SD), and are
    more often recorded on clinic microphone B (+1.4 SD acoustic offset).
    In the matched blind holdout, age/education/channel distributions are matched
    between AD and controls.
    A simple prototype/LDA classifier trained on the confounded cohort achieves
    high accuracy on the confounded test set via shortcuts, then collapses to
    chance on the matched holdout.
    """
    rng = random.Random(seed)

    def gen_cohort(n_per_class: int, confounded: bool) -> list[tuple[list[float], int]]:
        rows = []
        for label in (0, 1):
            for _ in range(n_per_class):
                if confounded and label == 1:
                    age = rng.gauss(0.9, 1.0)
                    edu = rng.gauss(-0.6, 1.0)
                    chan = rng.gauss(1.4, 1.0)
                else:
                    age = rng.gauss(0.0, 1.0)
                    edu = rng.gauss(0.0, 1.0)
                    chan = rng.gauss(0.0, 1.0)
                # Zero true cognitive difference between AD and control
                cog_noise = rng.gauss(0.0, 1.0)
                rows.append(([age, edu, chan, cog_noise], label))
        return rows

    train = gen_cohort(200, confounded=True)
    test_confounded = gen_cohort(200, confounded=True)
    test_matched = gen_cohort(200, confounded=False)

    # Fit nearest-centroid linear classifier (mean_1 - mean_0)
    d = 4
    m0 = [sum(x[i] for x, y in train if y == 0) / 200.0 for i in range(d)]
    m1 = [sum(x[i] for x, y in train if y == 1) / 200.0 for i in range(d)]
    w = [m1[i] - m0[i] for i in range(d)]
    b = -0.5 * sum(w[i] * (m1[i] + m0[i]) for i in range(d))

    def eval_acc(data: list[tuple[list[float], int]]) -> float:
        correct = sum(
            1 for x, y in data if (1 if sum(w[i] * x[i] for i in range(d)) + b >= 0 else 0) == y
        )
        return round(correct / len(data), 4)

    return {
        "seed": seed,
        "true_cognitive_effect_size": 0.0,
        "confounded_test_accuracy": eval_acc(test_confounded),
        "matched_holdout_accuracy": eval_acc(test_matched),
        "accuracy_drop_under_matching": round(
            eval_acc(test_confounded) - eval_acc(test_matched), 4
        ),
    }


def run_speaker_leakage_audit(seed: int = 20261131) -> dict:
    """
    Deterministic simulation with ZERO cognitive signal:
    60 speakers (30 AD, 30 Control), 6 utterances per speaker.
    Each speaker has a random 8-D voiceprint vector drawn identically for AD
    and Control; each utterance adds small within-speaker noise (SD=0.35).
    1-NN classification on utterance-level random split (speaker leakage) vs.
    strict speaker-disjoint split.
    """
    rng = random.Random(seed)
    n_speakers = 60
    utts_per_speaker = 6
    dim = 8

    utterances = []
    for spk in range(n_speakers):
        label = 1 if spk < n_speakers // 2 else 0
        voiceprint = [rng.gauss(0.0, 1.0) for _ in range(dim)]
        for _ in range(utts_per_speaker):
            vec = [v + rng.gauss(0.0, 0.35) for v in voiceprint]
            utterances.append((spk, vec, label))

    def nn1_acc(train_rows, test_rows) -> float:
        correct = 0
        for _, tv, ty in test_rows:
            best_y = min(
                train_rows,
                key=lambda r: sum((a - b) ** 2 for a, b in zip(tv, r[1])),
            )[2]
            if best_y == ty:
                correct += 1
        return round(correct / len(test_rows), 4)

    # Leaked utterance-level 75/25 split
    shuffled = utterances[:]
    rng.shuffle(shuffled)
    cut = int(0.75 * len(shuffled))
    leaked_acc = nn1_acc(shuffled[:cut], shuffled[cut:])

    # Strict speaker-disjoint 75/25 split (balanced)
    test_spks = set(range(0, 8)) | set(range(30, 38))
    train_disj = [u for u in utterances if u[0] not in test_spks]
    test_disj = [u for u in utterances if u[0] in test_spks]
    disjoint_acc = nn1_acc(train_disj, test_disj)

    return {
        "seed": seed,
        "true_cognitive_effect_size": 0.0,
        "n_speakers": n_speakers,
        "utterances_per_speaker": utts_per_speaker,
        "utterance_leaked_split_accuracy": leaked_acc,
        "speaker_disjoint_split_accuracy": disjoint_acc,
        "accuracy_drop_under_speaker_disjoint": round(leaked_acc - disjoint_acc, 4),
    }


def main() -> int:
    queried_at = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    paper = fetch_crossref(SOURCE_DOI)

    # ADReSS-M reported Greek test set (N = 46): baseline 34/46 (73.9%), top 40/46 (87.0%)
    base_ci = wilson_ci95(34, 46)
    top_ci = wilson_ci95(40, 46)
    ci_overlap = top_ci[0] <= base_ci[1]

    conf_audit = run_confounder_shortcut_audit()
    leak_audit = run_speaker_leakage_audit()

    results = {
        "problem_id": "HLTH-20068",
        "audit_timestamp_utc": queried_at,
        "source_paper_crossref": paper,
        "adress_m_published_stats": {
            "english_train_n": 237,
            "greek_test_n": 46,
            "baseline_accuracy_pct": round(100.0 * 34 / 46, 2),
            "baseline_wilson_95_ci": [round(100.0 * x, 2) for x in base_ci],
            "top_submission_accuracy_pct": round(100.0 * 40 / 46, 2),
            "top_submission_wilson_95_ci": [round(100.0 * x, 2) for x in top_ci],
            "baseline_and_top_95_cis_overlap": ci_overlap,
            "top_mmse_rmse": 3.727,
        },
        "confounder_shortcut_simulation": conf_audit,
        "speaker_leakage_simulation": leak_audit,
        "key_numbers": {
            "crossref_year": paper["year"],
            "crossref_citations": paper["cited_by_count"],
            "adress_m_greek_test_n": 46,
            "baseline_acc_pct_and_ci95": f"73.91% (95% CI: {100*base_ci[0]:.1f}%-{100*base_ci[1]:.1f}%)",
            "top_acc_pct_and_ci95": f"86.96% (95% CI: {100*top_ci[0]:.1f}%-{100*top_ci[1]:.1f}%)",
            "baseline_and_top_ci95_overlap": ci_overlap,
            "zero_signal_confounded_accuracy": conf_audit["confounded_test_accuracy"],
            "zero_signal_matched_holdout_accuracy": conf_audit["matched_holdout_accuracy"],
            "zero_signal_speaker_leaked_accuracy": leak_audit["utterance_leaked_split_accuracy"],
            "zero_signal_speaker_disjoint_accuracy": leak_audit["speaker_disjoint_split_accuracy"],
        },
        "audit_verdict": (
            "SPEC_UNMEASURABLE_AND_SHORTCUT_PRONE: Catalog entry is an unmeasurable "
            "OpenAlex placeholder with no verifier. Even on ADReSS-M (N=46 Greek test), "
            f"baseline (73.9%, CI {100*base_ci[0]:.1f}-{100*base_ci[1]:.1f}%) and top "
            f"(87.0%, CI {100*top_ci[0]:.1f}-{100*top_ci[1]:.1f}%) 95% CIs overlap; "
            f"zero-cognitive-signal shortcuts achieve {100*conf_audit['confounded_test_accuracy']:.1f}% "
            f"(age/edu/channel confounding) and {100*leak_audit['utterance_leaked_split_accuracy']:.1f}% "
            f"(speaker leakage) before collapsing to ~50% on matched/speaker-disjoint holdouts."
        ),
    }

    print(f"HLTH-20068 ADReSS-M Baseline Audit ({queried_at})")
    print(f"  Paper: {paper['title']} ({paper['journal']}, {paper['year']}, cites={paper['cited_by_count']})")
    print(f"  ADReSS-M Greek test (N=46): baseline 34/46 = 73.91% (95% CI {100*base_ci[0]:.1f}-{100*base_ci[1]:.1f}%)")
    print(f"                              top      40/46 = 86.96% (95% CI {100*top_ci[0]:.1f}-{100*top_ci[1]:.1f}%) | overlap={ci_overlap}")
    print(f"  Zero-signal age/edu/channel shortcut: {100*conf_audit['confounded_test_accuracy']:.1f}% (confounded) -> {100*conf_audit['matched_holdout_accuracy']:.1f}% (matched)")
    print(f"  Zero-signal speaker-leakage shortcut: {100*leak_audit['utterance_leaked_split_accuracy']:.1f}% (leaked) -> {100*leak_audit['speaker_disjoint_split_accuracy']:.1f}% (speaker-disjoint)")

    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-results-hlth20068.json"
    out_path.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"\nWrote {out_path}")

    ok = (
        paper["year"] == 2024
        and conf_audit["confounded_test_accuracy"] > (34.0 / 46.0)
        and conf_audit["matched_holdout_accuracy"] <= 0.58
        and leak_audit["utterance_leaked_split_accuracy"] >= 0.90
        and leak_audit["speaker_disjoint_split_accuracy"] <= 0.58
    )
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
