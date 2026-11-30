#!/usr/bin/env python3
"""
Baseline BCI clinical-trial & neural-drift simulation audit for LIFE-20059
("Grand challenges of brain computer interfaces in the years to come",
Front. Neurosci. 3:15, 2009, doi:10.3389/neuro.01.015.2009).

Why this baseline audit is needed:
  The catalog statement ("Peer-reviewed open frontier (2009, 48 citations)
  in Neuroscience > Computational Neuroscience. Ready for anti-loophole
  formalization, benchmarking, or verifiable breakthroughs.") is a specialty
  grand-challenge editorial tagged `tier2_simulation / docker_benchmark`
  with no implemented verifier (`verifiers/pending/life-20059` does not
  exist) and zero falsifiable hypothesis, recording modality (invasive
  intracortical/ECoG/endovascular vs. non-invasive EEG), multi-day
  calibration-free stability horizon, Information Transfer Rate (ITR),
  EMG/EOG artifact control, or chronic safety endpoint. Under this wording,
  a same-day offline EEG accuracy fit (>95% on healthy volunteers, often
  leaking EMG/EOG muscle artifacts) could falsely claim a "solution".

This zero-dependency (Python 3.12 stdlib only) script:
  1. Queries Crossref REST API for doi:10.3389/neuro.01.015.2009.
  2. Queries ClinicalTrials.gov v2 REST API for interventional BCI trials
     (all, randomized, invasive/implanted total vs. completed, and EEG).
  3. Runs a deterministic (seed=20059) 64-channel, 8-class neural-tuning-
     drift and EMG-artifact leakage simulation computing both decoding
     accuracy and Wolpaw Information Transfer Rate (ITR, bits/min at 1 s/
     trial) across Day 0, Day 30, Day 90 (no recalibration), and EMG-only
     shortcut vs. paralyzed (EMG-absent) test conditions.

Run:
  python3 jakeybakeypants-baseline-audit-life20059.py

Writes jakeybakeypants-baseline-results-life20059.json next to this script.
Exits 0 only if Crossref, ClinicalTrials.gov v2, and simulation checks
succeed.
"""
from __future__ import annotations

import datetime
import json
import math
import pathlib
import random
import urllib.parse
import urllib.request

SOURCE_DOI = "10.3389/neuro.01.015.2009"
HEADERS = {
    "User-Agent": "unsolved-science-life20059-audit/1.0",
    "Accept": "application/json",
}


def get_json(url: str) -> dict:
    req = urllib.request.Request(url, headers=HEADERS)
    with urllib.request.urlopen(req, timeout=30) as resp:
        return json.loads(resp.read().decode("utf-8"))


def fetch_crossref(doi: str) -> dict:
    m = get_json(f"https://api.crossref.org/works/{doi}")["message"]
    return {
        "doi": doi,
        "title": (m.get("title") or [""])[0],
        "authors": [
            f"{a.get('given', '')} {a.get('family', '')}".strip()
            for a in m.get("author", [])
        ],
        "journal": (m.get("container-title") or [""])[0],
        "year": m.get("published", {}).get("date-parts", [[None]])[0][0],
        "cited_by_count_crossref": int(m.get("is-referenced-by-count", 0)),
    }


def fetch_ctgov_count(term: str, adv: str) -> int:
    url = "https://clinicaltrials.gov/api/v2/studies?" + urllib.parse.urlencode(
        {"query.term": term, "filter.advanced": adv, "countTotal": "true", "pageSize": 1}
    )
    return int(get_json(url).get("totalCount", 0))


def wolpaw_itr_bpm(n_classes: int, acc: float, trial_sec: float = 1.0) -> float:
    """Wolpaw Information Transfer Rate in bits/minute."""
    p = max(1.0 / n_classes, min(acc, 0.999999))
    if p <= 1.0 / n_classes + 1e-9:
        return 0.0
    bits_per_trial = (
        math.log2(n_classes)
        + p * math.log2(p)
        + (1.0 - p) * math.log2((1.0 - p) / (n_classes - 1))
    )
    return round(max(0.0, bits_per_trial) * (60.0 / trial_sec), 2)


def run_drift_and_emg_simulation() -> dict:
    """
    Deterministic 64-channel, 8-class cosine-tuned neural decoder simulation.
    Day-0 templates are fitted by class-centroid matching (nearest-prototype
    linear decoder). Across Days 30 and 90, preferred directions rotate
    (electrode micromotion), baselines shift (gliosis), and channels drop out
    without recalibration. Separately evaluates an EMG-artifact shortcut
    decoder that fails completely when EMG is absent (paralyzed user).
    """
    rng = random.Random(20059)
    n_ch = 64
    n_cls = 8
    n_train = 800
    n_test = 1600
    noise_sd = 0.95

    # True Day-0 preferred directions & modulation depths per channel
    pds = [rng.uniform(0.0, 2.0 * math.pi) for _ in range(n_ch)]
    gains = [rng.uniform(0.6, 1.3) for _ in range(n_ch)]
    baselines = [rng.uniform(-0.3, 0.3) for _ in range(n_ch)]
    class_angles = [2.0 * math.pi * k / n_cls for k in range(n_cls)]

    def sample_trial(k: int, pd_shift: list[float], gain_scale: list[float], base_shift: list[float], active: list[bool]) -> list[float]:
        ang = class_angles[k]
        out = []
        for c in range(n_ch):
            if not active[c]:
                out.append(rng.gauss(0.0, noise_sd))
            else:
                mu = (baselines[c] + base_shift[c]) + (gains[c] * gain_scale[c]) * math.cos(ang - (pds[c] + pd_shift[c]))
                out.append(rng.gauss(mu, noise_sd))
        return out

    # Fit Day-0 class centroids
    zeros = [0.0] * n_ch
    ones = [1.0] * n_ch
    all_on = [True] * n_ch
    centroids = [[0.0] * n_ch for _ in range(n_cls)]
    counts = [0] * n_cls
    for i in range(n_train):
        k = i % n_cls
        x = sample_trial(k, zeros, ones, zeros, all_on)
        for c in range(n_ch):
            centroids[k][c] += x[c]
        counts[k] += 1
    for k in range(n_cls):
        centroids[k] = [v / counts[k] for v in centroids[k]]

    def eval_condition(pd_sd: float, gain_decay: float, base_sd: float, dropout_frac: float) -> dict:
        pd_shift = [rng.gauss(0.0, pd_sd) for _ in range(n_ch)]
        gain_scale = [max(0.1, rng.gauss(1.0 - gain_decay, 0.12)) for _ in range(n_ch)]
        base_shift = [rng.gauss(0.0, base_sd) for _ in range(n_ch)]
        n_drop = int(round(n_ch * dropout_frac))
        drop_idx = set(rng.sample(range(n_ch), n_drop))
        active = [c not in drop_idx for c in range(n_ch)]

        correct = 0
        for i in range(n_test):
            k = i % n_cls
            x = sample_trial(k, pd_shift, gain_scale, base_shift, active)
            # Nearest-centroid (cosine/Euclidean) classification
            best_k = min(
                range(n_cls),
                key=lambda j: sum((x[c] - centroids[j][c]) ** 2 for c in range(n_ch)),
            )
            if best_k == k:
                correct += 1
        acc = round(correct / n_test, 4)
        return {
            "accuracy": acc,
            "accuracy_pct": round(100.0 * acc, 2),
            "itr_bits_per_min": wolpaw_itr_bpm(n_cls, acc, trial_sec=1.0),
            "dropped_channels": n_drop,
        }

    day0 = eval_condition(pd_sd=0.0, gain_decay=0.0, base_sd=0.0, dropout_frac=0.0)
    day30 = eval_condition(pd_sd=0.85, gain_decay=0.25, base_sd=0.45, dropout_frac=0.10)
    day90 = eval_condition(pd_sd=1.45, gain_decay=0.45, base_sd=0.80, dropout_frac=0.20)

    # EMG-artifact shortcut: decoder relying on 2-channel jaw/ocular EMG (high SNR in able-bodied, 0 in paralyzed)
    emg_correct_able = 0
    emg_correct_paralyzed = 0
    for i in range(n_test):
        k = i % n_cls
        ang = class_angles[k]
        # Able-bodied user with subtle EMG coupling
        e1 = rng.gauss(3.2 * math.cos(ang), 0.35)
        e2 = rng.gauss(3.2 * math.sin(ang), 0.35)
        pred_able = min(
            range(n_cls),
            key=lambda j: (e1 - 3.2 * math.cos(class_angles[j])) ** 2 + (e2 - 3.2 * math.sin(class_angles[j])) ** 2,
        )
        if pred_able == k:
            emg_correct_able += 1
        # Paralyzed user (zero EMG signal, noise only)
        p1 = rng.gauss(0.0, 0.35)
        p2 = rng.gauss(0.0, 0.35)
        pred_para = min(
            range(n_cls),
            key=lambda j: (p1 - 3.2 * math.cos(class_angles[j])) ** 2 + (p2 - 3.2 * math.sin(class_angles[j])) ** 2,
        )
        if pred_para == k:
            emg_correct_paralyzed += 1

    emg_able_acc = round(emg_correct_able / n_test, 4)
    emg_para_acc = round(emg_correct_paralyzed / n_test, 4)

    return {
        "seed": 20059,
        "n_channels": n_ch,
        "n_classes": n_cls,
        "day_0_same_day_offline": day0,
        "day_30_no_recalibration": day30,
        "day_90_no_recalibration": day90,
        "emg_shortcut_able_bodied": {
            "accuracy": emg_able_acc,
            "accuracy_pct": round(100.0 * emg_able_acc, 2),
            "itr_bits_per_min": wolpaw_itr_bpm(n_cls, emg_able_acc, trial_sec=1.0),
        },
        "emg_shortcut_paralyzed_user": {
            "accuracy": emg_para_acc,
            "accuracy_pct": round(100.0 * emg_para_acc, 2),
            "itr_bits_per_min": wolpaw_itr_bpm(n_cls, emg_para_acc, trial_sec=1.0),
        },
    }


def main() -> int:
    audit_utc = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    source_meta = fetch_crossref(SOURCE_DOI)

    bci_all = fetch_ctgov_count(
        '"brain-computer interface" OR "brain computer interface"',
        "AREA[StudyType]INTERVENTIONAL",
    )
    bci_rand = fetch_ctgov_count(
        '"brain-computer interface" OR "brain computer interface"',
        "AREA[StudyType]INTERVENTIONAL AND AREA[DesignAllocation]RANDOMIZED",
    )
    bci_inv = fetch_ctgov_count(
        '("brain-computer interface" OR "brain computer interface") AND (intracortical OR "Utah array" OR ECoG OR electrocorticography OR endovascular OR implanted)',
        "AREA[StudyType]INTERVENTIONAL",
    )
    bci_inv_comp = fetch_ctgov_count(
        '("brain-computer interface" OR "brain computer interface") AND (intracortical OR "Utah array" OR ECoG OR electrocorticography OR endovascular OR implanted)',
        "AREA[StudyType]INTERVENTIONAL AND AREA[OverallStatus]COMPLETED",
    )
    bci_eeg = fetch_ctgov_count(
        '("brain-computer interface" OR "brain computer interface") AND (EEG OR electroencephalography)',
        "AREA[StudyType]INTERVENTIONAL",
    )

    sim = run_drift_and_emg_simulation()

    print("ClinicalTrials.gov v2 BCI trial audit:")
    print(f"  All interventional BCI trials:      {bci_all} (randomized: {bci_rand}, {round(100*bci_rand/bci_all, 2)}%)")
    print(f"  Invasive/implanted BCI trials:      {bci_inv} (completed: {bci_inv_comp}, {round(100*bci_inv_comp/bci_inv, 2)}%)")
    print(f"  Non-invasive EEG BCI trials:        {bci_eeg}")
    print("\nDeterministic 64-ch, 8-class Neural-Drift & EMG-Shortcut Simulation (seed=20059):")
    for k in ("day_0_same_day_offline", "day_30_no_recalibration", "day_90_no_recalibration", "emg_shortcut_able_bodied", "emg_shortcut_paralyzed_user"):
        v = sim[k]
        print(f"  {k:<30}: acc={v['accuracy_pct']:>6.2f}%, ITR={v['itr_bits_per_min']:>6.2f} bits/min")

    key_numbers = {
        "bci_interventional_trials_total": bci_all,
        "bci_randomized_trials": bci_rand,
        "bci_randomized_pct": round(100.0 * bci_rand / bci_all, 2),
        "bci_invasive_trials_total": bci_inv,
        "bci_invasive_trials_completed": bci_inv_comp,
        "bci_invasive_completed_pct": round(100.0 * bci_inv_comp / bci_inv, 2),
        "bci_eeg_trials_total": bci_eeg,
        "sim_day0_accuracy_pct": sim["day_0_same_day_offline"]["accuracy_pct"],
        "sim_day0_itr_bpm": sim["day_0_same_day_offline"]["itr_bits_per_min"],
        "sim_day30_accuracy_pct": sim["day_30_no_recalibration"]["accuracy_pct"],
        "sim_day30_itr_bpm": sim["day_30_no_recalibration"]["itr_bits_per_min"],
        "sim_day90_accuracy_pct": sim["day_90_no_recalibration"]["accuracy_pct"],
        "sim_day90_itr_bpm": sim["day_90_no_recalibration"]["itr_bits_per_min"],
        "sim_emg_able_accuracy_pct": sim["emg_shortcut_able_bodied"]["accuracy_pct"],
        "sim_emg_paralyzed_accuracy_pct": sim["emg_shortcut_paralyzed_user"]["accuracy_pct"],
        "source_paper_year": source_meta["year"],
        "source_paper_crossref_citations": source_meta["cited_by_count_crossref"],
        "benchmark_pass": (
            f"NOT MET (baseline audit only): ClinicalTrials.gov v2 documents {bci_all} interventional "
            f"BCI trials ({bci_rand} randomized={round(100*bci_rand/bci_all, 1)}%), with {bci_inv} "
            f"invasive/implanted trials of which only {bci_inv_comp} ({round(100*bci_inv_comp/bci_inv, 1)}%) "
            f"have completed. Our deterministic 64-ch, 8-class simulation shows same-day offline "
            f"decoding ({sim['day_0_same_day_offline']['accuracy_pct']}%, {sim['day_0_same_day_offline']['itr_bits_per_min']} "
            f"bits/min) collapses to {sim['day_30_no_recalibration']['accuracy_pct']}% ({sim['day_30_no_recalibration']['itr_bits_per_min']} "
            f"bits/min) at Day 30 and {sim['day_90_no_recalibration']['accuracy_pct']}% ({sim['day_90_no_recalibration']['itr_bits_per_min']} "
            f"bits/min) at Day 90 without recalibration, while an EMG-artifact shortcut scores "
            f"{sim['emg_shortcut_able_bodied']['accuracy_pct']}% in able-bodied users but collapses to "
            f"{sim['emg_shortcut_paralyzed_user']['accuracy_pct']}% (chance) in paralyzed users. "
            "LIFE-20059 is unmeasurable as written."
        ),
    }

    results = {
        "problem_id": "LIFE-20059",
        "source_paper": source_meta,
        "audit_timestamp_utc": audit_utc,
        "data_sources": {
            "crossref": f"https://api.crossref.org/works/{SOURCE_DOI}",
            "clinicaltrials_v2": "https://clinicaltrials.gov/api/v2/studies",
            "simulation": "Deterministic 64-channel, 8-class neural-drift & EMG-artifact leakage model (seed=20059)",
        },
        "key_numbers": key_numbers,
        "clinical_trials_bci": {
            "all_interventional": bci_all,
            "randomized": bci_rand,
            "invasive_total": bci_inv,
            "invasive_completed": bci_inv_comp,
            "eeg_total": bci_eeg,
        },
        "simulation_results": sim,
    }

    out = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-results-life20059.json"
    out.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"\nWrote {out}")
    print(f"Summary: {key_numbers['benchmark_pass']}")
    ok = bci_all > 0 and sim["day_0_same_day_offline"]["accuracy_pct"] > 95.0 and sim["day_90_no_recalibration"]["accuracy_pct"] < 50.0
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
