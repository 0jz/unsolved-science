#!/usr/bin/env python3
"""Audit Spanish-source loanword detection using the archived SaBor CLDF data."""

import argparse
from collections import Counter, defaultdict
import csv
from dataclasses import dataclass
import hashlib
import io
import json
from pathlib import Path
import statistics
import unicodedata
from urllib.request import urlopen


COMMIT = "03402f895bb2ff8aff55a1c0b1fa906756dbd298"
BASE = f"https://raw.githubusercontent.com/lexibank/sabor/{COMMIT}/cldf"
FILES = {
    "forms.csv": "e326a863f4015017aa970b0000c138e6e240cfce96fa5d38479577c5f4b0a0b1",
    "languages.csv": "34297953970089e4f07336719ca3d4ef08d39d956930edfd762553ec6d95bf85",
}
DONOR = "Spanish"
CUTOFF = 0.67
BUCKETS = 5


@dataclass(frozen=True)
class Recipient:
    language: str
    family: str
    concept_bucket: int
    tokens: tuple[str, ...]
    positive: bool
    donor_coverage: str
    distance: float


def load_csv(filename):
    with urlopen(f"{BASE}/{filename}", timeout=45) as response:
        raw = response.read()
    if hashlib.sha256(raw).hexdigest() != FILES[filename]:
        raise ValueError(f"Checksum mismatch: {filename}")
    return list(csv.DictReader(io.StringIO(raw.decode("utf-8"), newline="")))


def normalized_spelling(value):
    return " ".join(unicodedata.normalize("NFC", value).casefold().split())


def tokens(value):
    return tuple(unicodedata.normalize("NFC", value).split())


def normalized_distance(a, b):
    previous = list(range(len(b) + 1))
    for i, a_token in enumerate(a, 1):
        current = [i]
        for j, b_token in enumerate(b, 1):
            current.append(min(current[-1] + 1, previous[j] + 1, previous[j - 1] + (a_token != b_token)))
        previous = current
    return previous[-1] / max(len(a), len(b))


def concept_bucket(concept):
    digest = hashlib.sha256(concept.encode("utf-8")).digest()
    return int.from_bytes(digest, "big") % BUCKETS


def build_recipients(forms, languages):
    donor_forms = [row for row in forms if row["Language_ID"] == DONOR]
    if len({row["ID"] for row in forms}) != len(forms):
        raise ValueError("Unexpected duplicated form IDs")
    family_by_language = {row["ID"]: row["Family"] for row in languages}

    donor_tokens = defaultdict(list)
    donor_concepts = defaultdict(set)
    for row in donor_forms:
        concept = row["Parameter_ID"]
        donor_tokens[concept].append(tokens(row["Segments"]))
        for column in ("Form", "Value"):
            spelling = normalized_spelling(row[column])
            if spelling:
                donor_concepts[spelling].add(concept)

    recipients = []
    for row in forms:
        language = row["Language_ID"]
        if language == DONOR:
            continue
        concept = row["Parameter_ID"]
        segment_tokens = tokens(row["Segments"])
        family = family_by_language[language]
        if not concept or not segment_tokens or not family:
            raise ValueError(f"Missing required predictor or grouping value in {row['ID']}")
        positive = row["Donor_Language"] == DONOR and float(row["Borrowed_Score"]) >= CUTOFF
        coverage = "negative"
        if positive:
            matches = donor_concepts.get(normalized_spelling(row["Donor_Value"]), set())
            if concept in matches:
                coverage = "same_concept"
            elif matches:
                coverage = "other_concept_only"
            else:
                coverage = "no_exact_match"
        distance = min(
            (normalized_distance(segment_tokens, donor) for donor in donor_tokens[concept]),
            default=2.0,
        )
        recipients.append(Recipient(language, family, concept_bucket(concept), segment_tokens, positive, coverage, distance))
    return recipients, len(donor_forms)


def positive_f1(tp, fp, fn):
    divisor = 2 * tp + fp + fn
    return 2 * tp / divisor if divisor else 0.0


def fit_cutoff(train):
    counts_by_distance = defaultdict(Counter)
    for row in train:
        if row.distance <= 1:
            counts_by_distance[row.distance][row.positive] += 1

    positives = sum(row.positive for row in train)
    best_f1, best_threshold = 0.0, -1.0
    tp = fp = 0
    for distance, counts in sorted(counts_by_distance.items()):
        tp += counts[True]
        fp += counts[False]
        f1 = positive_f1(tp, fp, positives - tp)
        if f1 > best_f1:
            best_f1, best_threshold = f1, distance
    return best_threshold


def score(rows, predictions):
    counts = Counter(
        (row.positive, predicted) for row, predicted in zip(rows, predictions, strict=True)
    )
    tp, fp = counts[True, True], counts[False, True]
    tn, fn = counts[False, False], counts[True, False]
    other_concept = sum(row.donor_coverage == "other_concept_only" for row in rows)
    detected_other_concept = sum(
        row.donor_coverage == "other_concept_only" and predicted
        for row, predicted in zip(rows, predictions, strict=True)
    )
    return {
        "true_positive": tp,
        "false_positive": fp,
        "true_negative": tn,
        "false_negative": fn,
        "accuracy": (tp + tn) / len(rows),
        "recall": tp / (tp + fn) if tp + fn else 0.0,
        "positive_f1": positive_f1(tp, fp, fn),
        "other_concept_only_positives": other_concept,
        "other_concept_only_detected": detected_other_concept,
        "other_concept_only_recall": detected_other_concept / other_concept if other_concept else None,
    }


def held_out_baseline(recipients):
    families = sorted({row.family for row in recipients})
    by_family = {}
    for family in families:
        out_of_fold_rows = []
        out_of_fold_predictions = []
        for bucket in range(BUCKETS):
            test = [
                row for row in recipients if row.family == family and row.concept_bucket == bucket
            ]
            test_tokens = {row.tokens for row in test}
            train = [
                row for row in recipients
                if row.family != family and row.concept_bucket != bucket and row.tokens not in test_tokens
            ]
            if not test or not train:
                raise ValueError(f"Empty holdout or training fold: {family}, {bucket}")
            cutoff = fit_cutoff(train)
            out_of_fold_rows.extend(test)
            out_of_fold_predictions.extend(row.distance <= cutoff for row in test)
        by_family[family] = score(out_of_fold_rows, out_of_fold_predictions)
    if sum(sum(scores[name] for name in ("true_positive", "false_positive", "true_negative", "false_negative"))
           for scores in by_family.values()) != len(recipients):
        raise ValueError("Held-out scoring must cover every recipient row exactly once")
    return {
        "families": by_family,
        "folds": len(families) * BUCKETS,
        "macro_family_positive_f1": statistics.mean(metrics["positive_f1"] for metrics in by_family.values()),
        "pooled_other_concept_only_recall": (
            sum(metrics["other_concept_only_detected"] for metrics in by_family.values())
            / sum(metrics["other_concept_only_positives"] for metrics in by_family.values())
        ),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--output", type=Path,
        default=Path(__file__).with_name("jakeybakeypants-baseline-results-hum-20003.json"),
    )
    args = parser.parse_args()
    recipients, donor_count = build_recipients(load_csv("forms.csv"), load_csv("languages.csv"))
    coverage = Counter(row.donor_coverage for row in recipients if row.positive)
    keys = {
        "spanish_donor_rows": donor_count,
        "recipient_rows": len(recipients),
        "recipient_languages": len({row.language for row in recipients}),
        "positive_spanish_source_rows": sum(coverage.values()),
        "exact_donor_spelling_coverage": dict(sorted(coverage.items())),
        "always_negative": score(recipients, [False] * len(recipients)),
        "same_concept_edit_distance": held_out_baseline(recipients),
    }
    report = {
        "problem_id": "HUM-20003",
        "dataset": {
            "name": "SaBor v1.0 (Miller and List)",
            "doi": "10.5281/zenodo.7591335",
            "license": "CC-BY-4.0",
            "git_commit": COMMIT,
            "files": {name: {"url": f"{BASE}/{name}", "sha256": check} for name, check in FILES.items()},
        },
        "method": {
            "label": "Raw Donor_Language equals Spanish and Borrowed_Score >= 0.67",
            "coverage": "Exact Donor_Value match to the Spanish Form or Value after NFC, casefold and whitespace normalization",
            "held_out_baseline": "Minimum normalized token edit distance to same-concept Spanish forms, threshold chosen on training positive F1",
            "splits": "For each family and concept bucket, train on different families and buckets and drop exact held-out segment sequences",
        },
        "key_numbers": keys,
    }
    serialized = json.dumps(report, indent=2, allow_nan=False) + "\n"
    args.output.write_text(serialized, encoding="utf-8")
    print(serialized, end="")


if __name__ == "__main__":
    main()
