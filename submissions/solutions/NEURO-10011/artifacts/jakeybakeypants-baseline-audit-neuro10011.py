#!/usr/bin/env python3
"""
Baseline comparative-neuroscience & behavioral-confounder audit for NEURO-10011
("Animal consciousness": "What animals or other lifeforms have conscious experience?").

Why this baseline audit is needed:
  The catalog statement is a 9-word philosophical question from Wikipedia
  ("What animals or other lifeforms have conscious experience?") with zero
  operational definition of consciousness, zero taxon/species scope, zero
  falsifiable behavioral or neural criteria, zero associative-learning /
  Clever-Hans / reflexive-nociception confounder controls, and no
  implemented verifier (`verifiers/pending/neuro-10011` does not exist).
  Under this wording, any anthropomorphic anecdote (mirror self-recognition
  without sham-mark controls, reflexive withdrawal from heat/shock, or
  associative opt-out conditioning) or philosophical essay could falsely
  claim a "solution".

This zero-dependency (Python 3.12 stdlib only) script:
  1. Verifies 4 foundational comparative-consciousness papers live via
     Crossref REST API:
       - Birch, Schnell & Clayton (2020), Trends Cogn. Sci. (Dimensions of Animal Consciousness)
       - Nieder, Wagener & Rinnert (2020), Science (Corvid sensory consciousness correlate)
       - Sneddon et al. (2014), Anim. Behav. (Defining and assessing animal pain)
       - Casali et al. (2013), Sci. Transl. Med. (Perturbational Complexity Index, PCI* = 0.31)
  2. Runs a deterministic (seed=10011) simulation quantifying two core
     anti-loophole confounders:
       (a) Associative Q-learner vs. metacognitive transfer on 2AFC + opt-out
           (showing how a zero-metacognition Q-learner mimics metacognition
           in-distribution but collapses on novel zero-shot transfer without
           reward cues);
       (b) Reflexive nociception vs. integrative motivational tradeoff +
           Lempel-Ziv Perturbational Complexity Index (PCI) against the
           Casali et al. (2013) empirical wakefulness threshold (PCI* = 0.31).

Run:
  python3 jakeybakeypants-baseline-audit-neuro10011.py

Writes jakeybakeypants-baseline-results-neuro10011.json next to this script.
Exits 0 only if all 4 Crossref lookups and both confounder simulations
succeed.
"""
from __future__ import annotations

import datetime
import json
import math
import pathlib
import random
import urllib.request

FOUNDATIONAL_DOIS = [
    ("birch_et_al_2020", "10.1016/j.tics.2020.07.007"),
    ("nieder_et_al_2020", "10.1126/science.abb1447"),
    ("sneddon_et_al_2014", "10.1016/j.anbehav.2014.09.007"),
    ("casali_et_al_2013", "10.1126/scitranslmed.3006294"),
]

HEADERS = {
    "User-Agent": "unsolved-science-neuro10011-audit/1.0",
    "Accept": "application/json",
}


def fetch_crossref(doi: str) -> dict:
    req = urllib.request.Request(f"https://api.crossref.org/works/{doi}", headers=HEADERS)
    with urllib.request.urlopen(req, timeout=20) as resp:
        m = json.loads(resp.read().decode("utf-8"))["message"]
    return {
        "doi": doi,
        "title": (m.get("title") or [""])[0],
        "authors": [a.get("family", "") for a in m.get("author", [])[:6]],
        "journal": (m.get("container-title") or [""])[0],
        "year": m.get("published", {}).get("date-parts", [[None]])[0][0],
        "cited_by_count_crossref": int(m.get("is-referenced-by-count", 0)),
    }


def lempel_ziv_complexity(bits: str) -> int:
    """Standard LZ76 sub-string complexity count on a binary string."""
    n = len(bits)
    if n == 0:
        return 0
    c = 1
    l = 1
    i = 0
    k = 1
    k_max = 1
    while True:
        if bits[i + k - 1] == bits[l + k - 1]:
            k += 1
            if l + k > n:
                c += 1
                break
        else:
            if k > k_max:
                k_max = k
            i += 1
            if i == l:
                c += 1
                l += k_max
                if l + 1 > n:
                    break
                i = 0
                k = 1
                k_max = 1
            else:
                k = 1
    return c


def normalized_pci(bits: str) -> float:
    """Normalized Lempel-Ziv complexity proxy for Perturbational Complexity Index."""
    n = len(bits)
    p1 = bits.count("1") / n
    if p1 <= 0.0 or p1 >= 1.0:
        return 0.0
    h = -(p1 * math.log2(p1) + (1.0 - p1) * math.log2(1.0 - p1))
    c_lz = lempel_ziv_complexity(bits)
    return round((c_lz * math.log2(n)) / (n * h), 4)


def run_confounder_simulations() -> dict:
    rng = random.Random(10011)

    # 1. Associative Q-learner vs. Metacognitive Monitor on 2AFC + Opt-Out
    # Training: 2 stimulus classes (easy=0, hard=1). Opt-out pays +0.4; correct pays +1.0; error pays -0.5.
    # Associative Q-learner learns stimulus-ID -> opt-out value (zero internal uncertainty monitoring).
    q_opt = {0: 0.0, 1: 0.0}
    q_act = {0: 0.0, 1: 0.0}
    alpha = 0.05
    for _ in range(1500):
        diff = rng.choice([0, 1])
        p_corr = 0.95 if diff == 0 else 0.52
        # epsilon-greedy training
        if rng.random() < 0.15:
            choose_opt = rng.random() < 0.5
        else:
            choose_opt = q_opt[diff] > q_act[diff]
        if choose_opt:
            q_opt[diff] += alpha * (0.4 - q_opt[diff])
        else:
            r = 1.0 if rng.random() < p_corr else -0.5
            q_act[diff] += alpha * (r - q_act[diff])

    # Evaluate Q-learner in-distribution (familiar stimulus IDs) vs. zero-shot novel transfer (unseen stimulus IDs -> Q=0)
    def eval_opt_out(mode: str, n_trials: int = 2000) -> dict:
        opt_easy = opt_hard = n_easy = n_hard = 0
        for _ in range(n_trials):
            diff = rng.choice([0, 1])
            # Internal sensory evidence magnitude |e| (high on easy, low on hard)
            ev = abs(rng.gauss(2.2 if diff == 0 else 0.35, 0.7))
            if mode == "q_in_dist":
                # Small stochasticity on learned Q-values
                choose_opt = (q_opt[diff] + rng.gauss(0.0, 0.08)) > q_act[diff]
            elif mode == "q_zero_shot_transfer":
                # Novel stimulus modality with unseen ID: Q-table has no entry -> 50/50 uninformed choice
                choose_opt = rng.random() < 0.5
            else:
                # Metacognitive monitor uses internal evidence confidence |e| < theta (transfers zero-shot!)
                choose_opt = ev < 1.1
            if diff == 0:
                n_easy += 1
                opt_easy += int(choose_opt)
            else:
                n_hard += 1
                opt_hard += int(choose_opt)
        r_easy = round(100.0 * opt_easy / n_easy, 2)
        r_hard = round(100.0 * opt_hard / n_hard, 2)
        return {
            "opt_out_easy_pct": r_easy,
            "opt_out_hard_pct": r_hard,
            "uncertainty_selectivity_delta_pct": round(r_hard - r_easy, 2),
        }

    q_in = eval_opt_out("q_in_dist")
    q_xfer = eval_opt_out("q_zero_shot_transfer")
    meta_xfer = eval_opt_out("metacognitive_zero_shot_transfer")

    # 2. Reflexive nociception (stereotyped low-PCI wave) vs. Integrative cortical response (high-PCI)
    # Stereotyped/synchronized 512-bit spatiotemporal response (like NREM/anesthesia or spinal reflex)
    reflex_bits = ("1111111100000000" * 32)
    # Complex differentiated-yet-integrated spatiotemporal response (wakeful cortical-like)
    integrative_bits = "".join("1" if rng.random() < 0.35 else "0" for _ in range(512))
    pci_reflex = normalized_pci(reflex_bits)
    pci_integrative = normalized_pci(integrative_bits)

    return {
        "seed": 10011,
        "associative_q_learner_in_distribution": q_in,
        "associative_q_learner_zero_shot_transfer": q_xfer,
        "metacognitive_monitor_zero_shot_transfer": meta_xfer,
        "pci_reflexive_stereotyped": pci_reflex,
        "pci_integrative_differentiated": pci_integrative,
        "casali_2013_empirical_wakefulness_cutoff": 0.31,
    }


def main() -> int:
    audit_utc = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")

    lit: dict[str, dict] = {}
    print("Live Crossref verification of foundational comparative-consciousness literature:")
    for key, doi in FOUNDATIONAL_DOIS:
        meta = fetch_crossref(doi)
        lit[key] = meta
        print(f"  {key:<20}: {meta['authors'][0]} ({meta['year']}) - {meta['title']} [{meta['cited_by_count_crossref']} cites]")

    sim = run_confounder_simulations()
    print("\nDeterministic Anti-Loophole Confounder Simulation (seed=10011):")
    print(f"  Associative Q-learner (in-dist)        : hard={sim['associative_q_learner_in_distribution']['opt_out_hard_pct']}%, easy={sim['associative_q_learner_in_distribution']['opt_out_easy_pct']}%, delta=+{sim['associative_q_learner_in_distribution']['uncertainty_selectivity_delta_pct']}%")
    print(f"  Associative Q-learner (zero-shot xfer) : hard={sim['associative_q_learner_zero_shot_transfer']['opt_out_hard_pct']}%, easy={sim['associative_q_learner_zero_shot_transfer']['opt_out_easy_pct']}%, delta={sim['associative_q_learner_zero_shot_transfer']['uncertainty_selectivity_delta_pct']:+}%")
    print(f"  Metacognitive monitor (zero-shot xfer) : hard={sim['metacognitive_monitor_zero_shot_transfer']['opt_out_hard_pct']}%, easy={sim['metacognitive_monitor_zero_shot_transfer']['opt_out_easy_pct']}%, delta=+{sim['metacognitive_monitor_zero_shot_transfer']['uncertainty_selectivity_delta_pct']}%")
    print(f"  Normalized PCI (stereotyped reflex)    : {sim['pci_reflexive_stereotyped']} (cutoff 0.31)")
    print(f"  Normalized PCI (integrative complex)   : {sim['pci_integrative_differentiated']} (cutoff 0.31)")

    key_numbers = {
        "n_foundational_papers_verified_crossref": len(lit),
        "birch_2020_citations": lit["birch_et_al_2020"]["cited_by_count_crossref"],
        "nieder_2020_citations": lit["nieder_et_al_2020"]["cited_by_count_crossref"],
        "sneddon_2014_citations": lit["sneddon_et_al_2014"]["cited_by_count_crossref"],
        "casali_2013_citations": lit["casali_et_al_2013"]["cited_by_count_crossref"],
        "sim_q_learner_in_dist_selectivity_delta_pct": sim["associative_q_learner_in_distribution"]["uncertainty_selectivity_delta_pct"],
        "sim_q_learner_zero_shot_selectivity_delta_pct": sim["associative_q_learner_zero_shot_transfer"]["uncertainty_selectivity_delta_pct"],
        "sim_metacog_zero_shot_selectivity_delta_pct": sim["metacognitive_monitor_zero_shot_transfer"]["uncertainty_selectivity_delta_pct"],
        "sim_pci_reflexive": sim["pci_reflexive_stereotyped"],
        "sim_pci_integrative": sim["pci_integrative_differentiated"],
        "benchmark_pass": (
            "NOT MET (baseline audit only): NEURO-10011 ('What animals or other lifeforms have "
            "conscious experience?') has zero operational criteria, taxon scope, or verifier. "
            "Our deterministic confounder simulation shows a zero-metacognition associative Q-learner "
            f"achieves +{sim['associative_q_learner_in_distribution']['uncertainty_selectivity_delta_pct']}% "
            "opt-out selectivity on familiar training stimuli (mimicking metacognition) before collapsing "
            f"to {sim['associative_q_learner_zero_shot_transfer']['uncertainty_selectivity_delta_pct']:+}% "
            "on zero-shot novel-modality transfer (vs. "
            f"+{sim['metacognitive_monitor_zero_shot_transfer']['uncertainty_selectivity_delta_pct']}% for "
            f"genuine uncertainty monitoring), while stereotyped reflexive dynamics yield PCI={sim['pci_reflexive_stereotyped']} "
            f"(< 0.31 Casali cutoff) vs. {sim['pci_integrative_differentiated']} for integrative dynamics. "
            "Without multi-dimensional behavioral/neural dissociation protocols and associative-learning "
            "controls, NEURO-10011 is unmeasurable as written."
        ),
    }

    results = {
        "problem_id": "NEURO-10011",
        "audit_timestamp_utc": audit_utc,
        "data_sources": {
            "crossref": "https://api.crossref.org/works/<DOI>",
            "simulation": "Deterministic associative-Q-learner vs. metacognitive zero-shot transfer & LZ-PCI model (seed=10011)",
        },
        "key_numbers": key_numbers,
        "foundational_literature_crossref": lit,
        "confounder_simulation": sim,
    }

    out = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-results-neuro10011.json"
    out.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"\nWrote {out}")
    print(f"Summary: {key_numbers['benchmark_pass']}")
    ok = (
        len(lit) == len(FOUNDATIONAL_DOIS)
        and sim["associative_q_learner_in_distribution"]["uncertainty_selectivity_delta_pct"] > 80.0
        and abs(sim["associative_q_learner_zero_shot_transfer"]["uncertainty_selectivity_delta_pct"]) < 10.0
        and sim["pci_reflexive_stereotyped"] < 0.31 < sim["pci_integrative_differentiated"]
    )
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
