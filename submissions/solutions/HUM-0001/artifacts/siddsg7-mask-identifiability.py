"""Measure how much a source word list reveals about a fresh opaque symbol mask."""

import argparse
import csv
import hashlib
import json
import random
from collections import defaultdict
from pathlib import Path

DATASETS = {
    "Linear B": ("linear_b-greek.cog", "0e8099cd9f02c36fc14599d9bc12836489816c0b1d17f471e723b98c978b10fa"),
    "Ugaritic": ("uga-heb.no_spe.cog", "b4ef9c91a245cb1ff1583c56a3c243fb3db8078da12fb9b895982dffebe4fa7e"),
}
SEEDS = tuple(range(9001, 9021))
VISIBLE_PERCENT = (25, 50, 100)


def load_source(path, sha):
    if hashlib.sha256(path.read_bytes()).hexdigest() != sha:
        raise ValueError(f"Dataset checksum mismatch: {path}")
    with path.open(encoding="utf-8", newline="") as stream:
        rows = csv.reader(stream, delimiter="\t")
        next(rows)
        return sorted({left for left, _ in rows if left != "_"})


def signature(word):
    seen = {}
    return tuple(seen.setdefault(symbol, len(seen)) for symbol in word)


def reference_index(words):
    by_signature = defaultdict(list)
    for word in words:
        by_signature[signature(word)].append(tuple(dict.fromkeys(word)))
    return by_signature


def recover_map(masked_words, public_index):
    """Match only when all compatible public word types determine one candidate."""
    by_mask, by_raw = {}, {}
    constraints = [
        (tuple(dict.fromkeys(word)), public_index[signature(word)])
        for word in masked_words
    ]
    constraints.sort(key=lambda entry: len(entry[1]))
    while True:
        before = len(by_mask)
        for pattern, candidates in constraints:
            if all(label in by_mask for label in pattern):
                continue
            compatible = (
                candidate for candidate in candidates
                if all(
                    by_mask.get(label, symbol) == symbol and by_raw.get(symbol, label) == label
                    for label, symbol in zip(pattern, candidate)
                )
            )
            choice = next(compatible, None)
            if choice is not None and next(compatible, None) is None:
                for label, symbol in zip(pattern, choice):
                    by_mask[label] = symbol
                    by_raw[symbol] = label
        if len(by_mask) == before:
            return by_mask


def simulate(source, index, percent, seed):
    # Randomizing both word visibility and opaque IDs keeps the two inputs independent of row order.
    rng = random.Random(seed)
    shuffled = source.copy()
    rng.shuffle(shuffled)
    held_out_count = len(source) // 5
    held_out = shuffled[:held_out_count]
    training = shuffled[held_out_count:]
    visible = training[:len(training) * percent // 100]
    signs = sorted(set("".join(source)))
    labels = list(range(len(signs)))
    rng.shuffle(labels)
    raw_to_mask = dict(zip(signs, labels))

    masked_training = [tuple(raw_to_mask[symbol] for symbol in word) for word in visible]
    inferred = recover_map(masked_training, index)
    # These checks use the ground-truth mask only after inference.
    if any(raw_to_mask[symbol] != label for label, symbol in inferred.items()):
        raise AssertionError("Inconsistent mapping with a true public-reference superset")
    decoded = sum(
        all(raw_to_mask[symbol] in inferred for symbol in word)
        for word in held_out
    )
    return {
        "seed": seed,
        "masked_train_types": len(visible),
        "recovered_signs": len(inferred),
        "correctly_decoded_held_out_types": decoded,
    }


def stats(values, denominator):
    rates = [100 * value / denominator for value in values]
    return {
        "mean_pct": round(sum(rates) / len(rates), 4),
        "min_pct": round(min(rates), 4),
        "max_pct": round(max(rates), 4),
    }


def evaluate(source):
    index = reference_index(source)
    sign_count = len(set("".join(source)))
    held_out_count = len(source) // 5
    results = {}
    for percent in VISIBLE_PERCENT:
        trials = [simulate(source, index, percent, seed) for seed in SEEDS]
        results[str(percent)] = {
            "exact_sign_recovery": stats([trial["recovered_signs"] for trial in trials], sign_count),
            "exact_held_out_word_recovery": stats(
                [trial["correctly_decoded_held_out_types"] for trial in trials], held_out_count
            ),
            "trials": trials,
        }
    return {
        "public_source_types": len(source),
        "source_signs": sign_count,
        "held_out_word_types": held_out_count,
        "results_by_pct_of_training_types_visible": results,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("data_directory", type=Path, help="Path to NeuroDecipher/data")
    args = parser.parse_args()
    print(json.dumps({
        "public_reference": "NeuroDecipher source word types only; target column ignored",
        "datasets": {
            label: evaluate(load_source(args.data_directory / filename, sha))
            for label, (filename, sha) in DATASETS.items()
        },
    }, indent=2))


if __name__ == "__main__":
    main()
