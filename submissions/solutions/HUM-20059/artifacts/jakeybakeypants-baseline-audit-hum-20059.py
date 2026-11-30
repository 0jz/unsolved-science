#!/usr/bin/env python3
"""Audit syntax-only semantic-role shortcuts on two human-labeled UP corpora."""
import argparse
from collections import Counter, defaultdict
import hashlib
import json
from pathlib import Path
import re
from statistics import mean
from urllib.request import Request, urlopen

DATA = {
    "polish": (
        "GOLD_Polish-TrOntonotes",
        "7fbbc0f54a2105675f1c4103a35e466aaea1cf19",
        "pl_trontonotes-gold.conllup",
        "3a9a9ac2133a48a2e3b5e2627dc41fd0276fe1d15237f2cc9e572acf043339a3",
    ),
    "vietnamese": (
        "GOLD_Vietnamese-Tatoeba",
        "0b3cb751f272a09d585fcd32eaac146af89d8575",
        "vi_tatoeba-gold.conllup",
        "7815a23e8a8af14c2e1be873bbeb1c5ed881cd764431e69e4dc56bea25a5c21d",
    ),
}
FRAME = re.compile(r"[^\s.]+\.[0-9]{2}")
ROLE = re.compile(r"(?:[CR]-)?(?:A[0-5]|AA|AM-[A-Z]+)")
DOMINANT = {"A0", "A1"}
OUTPUT = Path(__file__).with_name("jakeybakeypants-baseline-results-hum-20059.json")


def read_gold(language, input_dir):
    repo, commit, filename, digest = DATA[language]
    url = f"https://raw.githubusercontent.com/UniversalPropositions/{repo}/{commit}/{filename}"
    if input_dir is None:
        request = Request(url, headers={"User-Agent": "UnsolvedScience-HUM-20059/1.0"})
        with urlopen(request, timeout=30) as response:
            raw = response.read()
    else:
        raw = (input_dir / filename).read_bytes()
    if hashlib.sha256(raw).hexdigest() != digest:
        raise ValueError(f"{language}: corpus SHA-256 differs from the pinned input")
    return raw.decode("utf-8-sig"), {"url": url, "sha256": digest}


def sentence_blocks(text):
    block = []
    for line in text.splitlines():
        if not line.strip():
            if block:
                yield block
                block = []
            continue
        if not line.startswith("#"):
            row = line.split("\t")
            if len(row) > 10 and all(not value for value in row[10:]):
                row = row[:10]
            if len(row) != 10:
                raise ValueError("Expected ten columns in the gold file format")
            if row[0].isdigit():
                block.append(row)
    if block:
        yield block


def parse_gold(text):
    sentences = []
    counts = Counter()
    for rows in sentence_blocks(text):
        counts["sentences"] += 1
        tokens = {row[0]: row for row in rows}
        if len(tokens) != len(rows):
            raise ValueError("Duplicate token ID in a sentence")
        arguments = defaultdict(set)
        for pred_id, _, _, _, _, _, _, _, frame, field in rows:
            if field == "_":
                continue
            for item in field.split("|"):
                label, _, head = item.partition(":")
                if not FRAME.fullmatch(frame):
                    counts["items_excluded_invalid_frames"] += 1
                elif not ROLE.fullmatch(label) or head not in tokens:
                    counts["items_excluded_invalid_roles_or_heads"] += 1
                else:
                    tags = arguments[frame, pred_id, head]
                    if label in tags:
                        counts["deduplicated_identical_arcs"] += 1
                    tags.add(label)
        records = []
        for (frame, pred_id, head), labels in sorted(arguments.items()):
            token = tokens[head]
            basic_relation = token[7].lower().split(":", 1)[0]
            records.append((frame, (basic_relation, token[6] == pred_id), frozenset(labels)))
        text_key = tuple(row[1].casefold() for row in rows)
        sentences.append((text_key, records))
    for key in (
        "items_excluded_invalid_frames", "items_excluded_invalid_roles_or_heads",
        "deduplicated_identical_arcs",
    ):
        counts[key] += 0
    return sentences, dict(counts)


def lemma(records_frame):
    return records_frame.rsplit(".", 1)[0]


def heldout_lemma(frame):
    token = f"HUM-20059-B1|{lemma(frame)}".encode()
    return int.from_bytes(hashlib.sha256(token).digest()[:8], "big") % 5 == 4


def development_split(sentences):
    reserved_text = {
        text for text, records in sentences
        if any(heldout_lemma(frame) for frame, _, _ in records)
    }
    development = [
        item for text, records in sentences if text not in reserved_text for item in records
    ]
    holdout = [
        item for _, records in sentences for item in records if heldout_lemma(item[0])
    ]
    dev_lemmas = {lemma(frame) for frame, _, _ in development}
    holdout_lemmas = {lemma(frame) for frame, _, _ in holdout}
    if dev_lemmas & holdout_lemmas:
        raise ValueError("Gold predicates from held-out frame lemmas entered development")
    return development, holdout, len(reserved_text)


def majority(counts):
    return min(counts, key=lambda key: (-counts[key], key))


def fit_models(training):
    common = Counter(label for _, _, labels in training for label in labels)
    default_label = majority(common)
    relations = defaultdict(Counter)
    for _, feature, labels in training:
        relations[feature].update(labels)
    lookup = {feature: majority(counts) for feature, counts in relations.items()}
    return default_label, lookup


def micro_f1(tp, fp, fn):
    denominator = 2 * tp + fp + fn
    return 2 * tp / denominator if denominator else 0.0


def score(records, prediction):
    gold_support = Counter()
    predicted_support = Counter()
    exact = Counter()
    for _, feature, labels in records:
        tag = prediction(feature)
        gold_support.update(labels)
        predicted_support[tag] += 1
        if tag in labels:
            exact[tag] += 1
    eligible = sorted(label for label, n in gold_support.items() if n >= 5 and label not in DOMINANT)
    if not eligible:
        raise ValueError("No eligible non-dominant role for the macro score")
    macro = mean(
        micro_f1(exact[label], predicted_support[label] - exact[label], gold_support[label] - exact[label])
        for label in eligible
    )
    correct, predicted, gold = exact.total(), predicted_support.total(), gold_support.total()
    return {
        "exact_tag_micro_f1": round(micro_f1(correct, predicted - correct, gold - correct), 8),
        "non_a0_a1_exact_tag_macro_f1": round(macro, 8),
        "scored_non_a0_a1_labels": eligible,
        "correct_arcs": correct,
        "predicted_arcs": predicted,
    }


def evaluate(records, default_label, lookup):
    subj_roles = Counter(
        tag for _, feature, labels in records if feature == ("nsubj", True) for tag in labels
    )
    gold_roles = Counter(tag for _, _, labels in records for tag in labels)
    return {
        "predicate_head_pairs": len(records),
        "unique_frame_lemmas": len({lemma(frame) for frame, _, _ in records}),
        "gold_arcs": gold_roles.total(),
        "gold_role_counts": dict(gold_roles),
        "gold_arcs_on_direct_nsubj_by_role": dict(subj_roles),
        "gold_argument_head_oracle_unlabeled_f1": 1.0,
        "majority_role_with_gold_heads": score(records, lambda _: default_label),
        "syntax_lookup_with_gold_heads": score(records, lambda feature: lookup.get(feature, default_label)),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input-dir", type=Path, help="Replay the two exact pinned source files")
    parser.add_argument("--output", type=Path, default=OUTPUT)
    args = parser.parse_args()
    sources, corpora, parsing = {}, {}, {}
    for language in DATA:
        source_text, sources[language] = read_gold(language, args.input_dir)
        corpora[language], parsing[language] = parse_gold(source_text)
    training, heldout, reserved_keys = development_split(corpora["polish"])
    vietnamese = [record for _, records in corpora["vietnamese"] for record in records]
    default_label, lookup = fit_models(training)
    report = {
        "problem_id": "HUM-20059",
        "sources": sources,
        "baseline_default_role": default_label,
        "key_numbers": {
            "input_transparency": parsing,
            "polish_development_pairs": len(training),
            "polish_development_unique_frame_lemmas": len({lemma(frame) for frame, _, _ in training}),
            "polish_reserved_distinct_sentence_token_sequences": reserved_keys,
            "polish_heldout_frame_lemmas": evaluate(heldout, default_label, lookup),
            "vietnamese_heldout_corpus": evaluate(vietnamese, default_label, lookup),
        },
    }
    result = json.dumps(report, indent=2, sort_keys=True, allow_nan=False) + "\n"
    args.output.write_text(result, encoding="utf-8")
    print(result, end="")


if __name__ == "__main__":
    main()
