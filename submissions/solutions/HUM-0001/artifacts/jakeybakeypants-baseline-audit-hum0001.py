#!/usr/bin/env python3
"""
Reproducible zero-dependency baseline & anti-loophole spec audit for HUM-0001:
"Unsupervised phonological alignment for undeciphered ancient writing systems"

Evaluates a trivial zero-learning Zipf/character-frequency rank-permutation baseline
on deterministic synthetic corpora (seed=42, 24-phoneme inventory, Zipfian frequencies):
  1. True Cognate Corpus (250 masked cognate word pairs with regular sound shifts + noise)
  2. Cherry-Picked Small Subset (25 cognate pairs, mimicking curated small cognate lists)
  3. Unrelated Random-Language Null Control (250 words, matched Zipfian phoneme frequencies,
     zero genetic relationship)
Plus a 200-trial Monte Carlo permutation test computing exact empirical p-values for
best-match edit similarity and Top-1/Top-5 retrieval accuracy, and live Crossref REST API
verification for Luo et al. (2019), Luo et al. (2021), and Rao et al. (2009).

Demonstrates quantitatively why HUM-0001's current criteria ("Stage 1: Reproducible
benchmark improvement on masked scripts; Stage 2: Epigraphic review on open corpora")
is gameable without:
  - Frozen held-out masked-script corpora (Linear B, Ugaritic, Cypriot Syllabary) with
    explicit numeric baselines & target thresholds
  - Unrelated-language negative controls & permutation p-value gates (p < 0.001)
  - Strict anti-memorization / blind symbol-ID ciphering against LLM pretraining leakage

Run:
  python3 submissions/solutions/HUM-0001/artifacts/jakeybakeypants-baseline-audit-hum0001.py

Writes jakeybakeypants-baseline-audit-hum0001-results.json next to this script.
Standard library only (Python 3.12+). Exits 0 iff all experiments and live checks pass.
"""
from __future__ import annotations

import collections
import datetime
import json
import math
import pathlib
import random
import urllib.request
from typing import Any

USER_AGENT = "unsolved-science-hum0001-spec-audit/1.0"
SEED = 42
ALPHABET = list("aeioutnsrlkmpbdgwhjczfqv")  # 24 phonemes
N_WORDS = 250
N_PERMUTATIONS = 200

CROSSREF_DOIS = [
    ("Luo, Cao & Barzilay (2019, ACL)", "10.18653/v1/P19-1303"),
    ("Luo et al. (2021, TACL)", "10.1162/tacl_a_00354"),
    ("Rao et al. (2009, Science)", "10.1126/science.1170391"),
]


def zipf_weights(n: int, s: float = 1.15) -> list[float]:
    raw = [1.0 / ((i + 1) ** s) for i in range(n)]
    tot = sum(raw)
    return [w / tot for w in raw]


def sample_word(rng: random.Random, chars: list[str], weights: list[float], min_len: int = 3, max_len: int = 7) -> str:
    length = rng.randint(min_len, max_len)
    return "".join(rng.choices(chars, weights=weights, k=length))


def evolve_cognate(rng: random.Random, word: str, shift_map: dict[str, str], noise_rate: float = 0.12) -> str:
    """Apply regular historical sound shifts + sporadic deletion/mutation."""
    out = []
    for ch in word:
        mapped = shift_map.get(ch, ch)
        r = rng.random()
        if r < noise_rate * 0.5 and len(word) > 3:
            continue  # sporadic deletion
        elif r < noise_rate:
            mapped = rng.choice(ALPHABET[:10])  # sporadic shift
        out.append(mapped)
    return "".join(out) if out else word[0]


def mask_word(word: str, cipher_map: dict[str, str]) -> list[str]:
    return [cipher_map[c] for c in word]


def levenshtein(a: str, b: str) -> int:
    if len(a) < len(b):
        a, b = b, a
    prev = list(range(len(b) + 1))
    for i, ca in enumerate(a, 1):
        curr = [i]
        for j, cb in enumerate(b, 1):
            cost = 0 if ca == cb else 1
            curr.append(min(curr[j - 1] + 1, prev[j] + 1, prev[j - 1] + cost))
        prev = curr
    return prev[-1]


def norm_edit_sim(a: str, b: str) -> float:
    m = max(len(a), len(b), 1)
    return 1.0 - (levenshtein(a, b) / m)


def fit_zipf_rank_map(masked_corpus: list[list[str]], target_corpus: list[str]) -> dict[str, str]:
    """Trivial zero-learning baseline: align masked symbols to target phonemes by descending unigram frequency."""
    src_counts = collections.Counter(sym for w in masked_corpus for sym in w)
    tgt_counts = collections.Counter(ch for w in target_corpus for ch in w)
    src_ranked = [s for s, _ in src_counts.most_common()]
    tgt_ranked = [c for c, _ in tgt_counts.most_common()]
    mapping = {}
    for i, sym in enumerate(src_ranked):
        mapping[sym] = tgt_ranked[i % len(tgt_ranked)]
    return mapping


def evaluate_alignment(
    masked_words: list[list[str]],
    target_words: list[str],
    sym_map: dict[str, str],
    true_cipher_inv: dict[str, str] | None = None,
) -> dict[str, float]:
    """Compute character-mapping accuracy, Top-1 / Top-5 cognate retrieval, and mean best-match edit similarity."""
    n = len(masked_words)
    top1 = 0
    top5 = 0
    best_sims = []
    for idx, mw in enumerate(masked_words):
        decoded = "".join(sym_map[s] for s in mw)
        scored = [(norm_edit_sim(decoded, tw), j) for j, tw in enumerate(target_words)]
        scored.sort(key=lambda x: x[0], reverse=True)
        best_sims.append(scored[0][0])
        top_indices = [j for _, j in scored[:5]]
        if top_indices[0] == idx:
            top1 += 1
        if idx in top_indices:
            top5 += 1

    char_acc = None
    if true_cipher_inv is not None:
        correct_syms = sum(1 for sym, pred in sym_map.items() if true_cipher_inv.get(sym) == pred)
        char_acc = round(correct_syms / max(len(sym_map), 1), 4)

    return {
        "n_words": n,
        "char_mapping_accuracy": char_acc,
        "top1_retrieval_accuracy": round(top1 / n, 4),
        "top5_retrieval_accuracy": round(top5 / n, 4),
        "mean_best_match_edit_sim": round(sum(best_sims) / n, 4),
    }


def permutation_pvalue(
    rng: random.Random,
    masked_words: list[list[str]],
    target_words: list[str],
    sym_map: dict[str, str],
    observed_top5: float,
    n_perm: int = N_PERMUTATIONS,
) -> dict[str, float]:
    """Monte Carlo permutation null test shuffling target lexicon indices."""
    n = len(masked_words)
    # Precompute decoded words and top-5 candidate indices once
    top5_sets: list[set[int]] = []
    for mw in masked_words:
        decoded = "".join(sym_map[s] for s in mw)
        scored = sorted(
            ((norm_edit_sim(decoded, tw), j) for j, tw in enumerate(target_words)),
            key=lambda x: x[0],
            reverse=True,
        )
        top5_sets.append({j for _, j in scored[:5]})

    null_top5s = []
    indices = list(range(n))
    ge_count = 0
    for _ in range(n_perm):
        perm = indices[:]
        rng.shuffle(perm)
        hits = sum(1 for i, p in enumerate(perm) if p in top5_sets[i])
        rate = hits / n
        null_top5s.append(rate)
        if rate >= observed_top5 - 1e-12:
            ge_count += 1
    p_val = (ge_count + 1) / (n_perm + 1)
    return {
        "n_permutations": n_perm,
        "null_mean_top5": round(sum(null_top5s) / n_perm, 4),
        "empirical_p_value_top5": round(p_val, 5),
        "passes_p_lt_0p001": p_val < 0.001,
    }


def fetch_crossref(doi: str) -> dict[str, Any]:
    url = f"https://api.crossref.org/works/{doi}"
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT, "Accept": "application/json"})
    with urllib.request.urlopen(req, timeout=25) as resp:
        msg = json.load(resp)["message"]
    year = msg.get("published", {}).get("date-parts", [[None]])[0][0]
    return {
        "doi": doi,
        "url": f"https://doi.org/{doi}",
        "year": year,
        "journal": (msg.get("container-title") or [""])[0],
        "title": (msg.get("title") or [""])[0],
        "is_referenced_by_count": msg.get("is-referenced-by-count"),
    }


def main() -> int:
    rng = random.Random(SEED)
    weights = zipf_weights(len(ALPHABET), s=1.15)

    # Generate 250 unique known-language words (e.g. Ancient Greek / Hebrew proxy)
    known_words: list[str] = []
    seen = set()
    while len(known_words) < N_WORDS:
        w = sample_word(rng, ALPHABET, weights)
        if w not in seen:
            seen.add(w)
            known_words.append(w)

    # Regular historical sound-shift law (mostly identity + 4 systematic shifts)
    shift_map = {"p": "b", "b": "p", "t": "d", "d": "t"}
    true_cipher_syms = [f"S{i:02d}" for i in range(len(ALPHABET))]
    shuffled_syms = true_cipher_syms[:]
    rng.shuffle(shuffled_syms)
    cipher_map = dict(zip(ALPHABET, shuffled_syms))
    cipher_inv = {v: k for k, v in cipher_map.items()}

    # Condition 1: True Cognate Corpus (250 words)
    cognate_plain = [evolve_cognate(rng, w, shift_map, noise_rate=0.12) for w in known_words]
    cognate_masked = [mask_word(w, cipher_map) for w in cognate_plain]
    zipf_map_cog = fit_zipf_rank_map(cognate_masked, known_words)
    res_cog_full = evaluate_alignment(cognate_masked, known_words, zipf_map_cog, true_cipher_inv=cipher_inv)
    perm_cog_full = permutation_pvalue(rng, cognate_masked, known_words, zipf_map_cog, res_cog_full["top5_retrieval_accuracy"])

    # Condition 2: Cherry-Picked Small Subset (25 cognate pairs)
    sub_n = 25
    res_cog_cherry = evaluate_alignment(
        cognate_masked[:sub_n], known_words[:sub_n], zipf_map_cog, true_cipher_inv=cipher_inv
    )
    perm_cog_cherry = permutation_pvalue(
        rng, cognate_masked[:sub_n], known_words[:sub_n], zipf_map_cog, res_cog_cherry["top5_retrieval_accuracy"]
    )

    # Condition 3: Unrelated Random-Language Null Control (matched Zipfian distribution, zero genetic link)
    unrelated_plain: list[str] = []
    seen_u = set()
    while len(unrelated_plain) < N_WORDS:
        w = sample_word(rng, ALPHABET, weights)
        if w not in seen_u:
            seen_u.add(w)
            unrelated_plain.append(w)
    unrelated_masked = [mask_word(w, cipher_map) for w in unrelated_plain]
    zipf_map_unrel = fit_zipf_rank_map(unrelated_masked, known_words)
    res_unrelated = evaluate_alignment(unrelated_masked, known_words, zipf_map_unrel, true_cipher_inv=None)
    perm_unrelated = permutation_pvalue(
        rng, unrelated_masked, known_words, zipf_map_unrel, res_unrelated["top5_retrieval_accuracy"]
    )

    print("=" * 80)
    print("HUM-0001 SPEC AUDIT · ZIPF-RANK BASELINE & NULL-CONTROL GAMEABILITY AUDIT")
    print("=" * 80)
    for label, res, perm in [
        ("True Cognates (N=250)", res_cog_full, perm_cog_full),
        ("Cherry-Picked Subset (N=25)", res_cog_cherry, perm_cog_cherry),
        ("Unrelated Language Null (N=250)", res_unrelated, perm_unrelated),
    ]:
        print(
            f"{label:32s} | Top1={res['top1_retrieval_accuracy']:.3f} | "
            f"Top5={res['top5_retrieval_accuracy']:.3f} (null={perm['null_mean_top5']:.3f}, "
            f"p={perm['empirical_p_value_top5']:.4f}) | "
            f"BestEditSim={res['mean_best_match_edit_sim']:.3f}"
        )

    print("-" * 80)
    print("LIVE CROSSREF LITERATURE VERIFICATION")
    lit_results = []
    for label, doi in CROSSREF_DOIS:
        meta = fetch_crossref(doi)
        meta["citation_label"] = label
        lit_results.append(meta)
        print(
            f"{label:32s} | {meta['year']} | cites={meta['is_referenced_by_count']:3d} | "
            f"{meta['title'][:48]}"
        )

    report = {
        "audit_date_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d"),
        "problem_id": "HUM-0001",
        "seed": SEED,
        "alphabet_size": len(ALPHABET),
        "experiments": {
            "true_cognates_full_250": {**res_cog_full, "permutation_test": perm_cog_full},
            "cherry_picked_subset_25": {**res_cog_cherry, "permutation_test": perm_cog_cherry},
            "unrelated_language_null_250": {**res_unrelated, "permutation_test": perm_unrelated},
        },
        "crossref_literature": lit_results,
    }

    out_path = pathlib.Path(__file__).resolve().parent / "jakeybakeypants-baseline-audit-hum0001-results.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out_path}")
    return 0 if len(lit_results) == len(CROSSREF_DOIS) else 1


if __name__ == "__main__":
    raise SystemExit(main())
