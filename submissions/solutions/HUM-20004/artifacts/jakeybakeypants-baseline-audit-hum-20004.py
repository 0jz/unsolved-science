#!/usr/bin/env python3
"""Test whether reading agreement can mask missed secondary exemplars."""
import argparse
import csv
import hashlib
import io
import json
from pathlib import Path
import random
import tarfile
from urllib.request import Request, urlopen

ARCHIVES = {
    "Fournival": (
        "Fournival/Fourni3_num.csv",
        "1b7468014139371538b3bc65042c6f58d3bf6037feb62729b85630e799d1c083",
    ),
    "Parzival": (
        "Parzival/parzival_num.csv",
        "82f808353813a1b0fd027abd97aa072b064db76a7582a58ba9cd3eed3cce6c4c",
    ),
}
BASE_URL = "https://zenodo.org/records/1098058/files"
FRACTIONS = (10, 25)
SEED = 20004
DRAWS = 1200
OUTPUT = Path(__file__).with_name("jakeybakeypants-baseline-results-hum-20004.json")


def load_collation(name, archive_dir):
    member_name, pinned_hash = ARCHIVES[name]
    url = f"{BASE_URL}/{name}.tar?download=1"
    if archive_dir is None:
        request = Request(url, headers={"User-Agent": "UnsolvedScience-HUM-20004/1.0"})
        with urlopen(request, timeout=40) as response:
            contents = response.read()
    else:
        contents = (archive_dir / f"{name}.tar").read_bytes()
    digest = hashlib.sha256(contents).hexdigest()
    if digest != pinned_hash:
        raise ValueError(f"{name}: archive SHA-256 differs from pinned version")
    with tarfile.open(fileobj=io.BytesIO(contents), mode="r:*") as archive:
        with archive.extractfile(member_name) as member:
            rows = list(csv.reader(io.TextIOWrapper(member, encoding="utf-8-sig")))
    header, *data = rows
    witnesses = header[1:]
    if len(set(witnesses)) != len(witnesses) or len(witnesses) < 3:
        raise ValueError(f"{name}: invalid witness labels")
    retained = []
    ids = set()
    for row in data:
        if len(row) != len(header) or not row[0].isdigit() or row[0] in ids:
            raise ValueError(f"{name}: malformed or duplicate locus")
        ids.add(row[0])
        readings = row[1:]
        if any(value != "NC" and (not value.isdigit() or int(value) < 1) for value in readings):
            raise ValueError(f"{name}: unexpected reading value")
        if "NC" not in readings and len(set(readings)) > 1:
            retained.append(readings)
    metadata = {
        "archive": url,
        "archive_sha256": digest,
        "csv_member": member_name,
        "witnesses": len(witnesses),
        "encoded_loci": len(data),
        "complete_variable_loci": len(retained),
    }
    return retained, metadata


def random_edits(recipient, positions, observed_at, rng):
    result = list(recipient)
    for i in positions:
        alternatives = [reading for reading in observed_at[i] if reading != result[i]]
        result[i] = rng.choice(alternatives)
    return result


def closest(recipient, exemplars):
    mismatches = [
        sum(ra != rb for ra, rb in zip(recipient, exemplar))
        for exemplar in exemplars
    ]
    estimate = min(range(len(exemplars)), key=mismatches.__getitem__)
    return estimate, mismatches[estimate]


def ratio(numerator, denominator):
    return round(numerator / denominator, 8) if denominator else None


def test(loci, percent, seed):
    rng = random.Random(seed)
    exemplars = list(zip(*loci))
    witness_count = len(exemplars)
    # Keep reference codes as categorical labels with empirical column order.
    observed_at = [sorted(set(readings)) for readings in loci]
    count = len(loci)
    width = max(1, count * percent // 100)
    noise_sites = max(1, count // 50)
    mimic_sites = tuple(range(count))
    positive_observable = 0
    positive_ambiguous = 0
    matches = primary_hits = positive_all_edges_hits = 0
    null_primary_hits = 0
    indistinguishable_positive_trials = 0
    for _ in range(DRAWS):
        primary_id, donor_id = rng.sample(range(witness_count), 2)
        primary, donor = exemplars[primary_id], exemplars[donor_id]
        start = rng.randrange(count - width + 1)
        end = start + width
        graft = donor[start:end]
        changed_sites = [i for i in range(start, end) if primary[i] != donor[i]]
        edit_sites = rng.sample(mimic_sites, noise_sites)
        null = random_edits(primary, changed_sites, observed_at, rng)
        null = random_edits(null, edit_sites, observed_at, rng)
        null_primary_hits += closest(null, exemplars)[0] == primary_id
        if not changed_sites:
            indistinguishable_positive_trials += 1
            continue
        positive_observable += 1
        positive_ambiguous += sum(
            exemplar[start:end] == graft
            for i, exemplar in enumerate(exemplars) if i != primary_id
        ) > 1
        recipient = random_edits(primary[:start] + graft + primary[end:], edit_sites, observed_at, rng)
        primary_guess, mismatch = closest(recipient, exemplars)
        primary_hits += primary_guess == primary_id
        matches += count - mismatch
        # All-edges declares every remaining older exemplar as secondary.
        positive_all_edges_hits += donor_id != primary_guess
    return {
        "tract_percent_of_loci": percent,
        "tract_width_loci": width,
        "independent_noise_edits_per_trial": noise_sites,
        "positive_injections": DRAWS,
        "positive_injections_with_reading_changes": positive_observable,
        "positive_injections_with_zero_reading_changes": indistinguishable_positive_trials,
        "changed_positives_with_multiple_oracle_compatible_donors": positive_ambiguous,
        "changed_positives_oracle_ambiguity_rate": ratio(positive_ambiguous, positive_observable),
        "matched_no_secondary_edge_controls": DRAWS,
        "single_parent": {
            "reading_agreement_on_changed_positives": ratio(matches, count * positive_observable),
            "primary_accuracy_on_changed_positives": ratio(primary_hits, positive_observable),
            "primary_accuracy_on_nulls": ratio(null_primary_hits, DRAWS),
            "secondary_edge_recall_on_changed_positives": 0.0,
            "null_secondary_false_alarm_rate": 0.0,
        },
        "all_remaining_edges": {
            "secondary_edge_recall_on_changed_positives": ratio(
                positive_all_edges_hits, positive_observable
            ),
            "secondary_edge_precision_on_changed_positives": ratio(
                positive_all_edges_hits, positive_observable * (witness_count - 1)
            ),
            "null_secondary_false_alarm_rate": 1.0,
        },
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive-dir", type=Path, help="Replay the same two pinned TAR files locally")
    parser.add_argument("--output", type=Path, default=OUTPUT)
    args = parser.parse_args()
    report = {"problem_id": "HUM-20004", "seed": SEED, "data": {}, "key_numbers": {}}
    for archive_index, name in enumerate(ARCHIVES):
        loci, metadata = load_collation(name, args.archive_dir)
        split = len(loci) * 2 // 5 if name == "Fournival" else 0
        evaluation = loci[split:]
        if len(evaluation) < 30:
            raise ValueError(f"{name}: too few eligible evaluation loci")
        report["data"][name] = metadata
        report["key_numbers"][name] = {
            "development_loci": split,
            "evaluation_loci": len(evaluation),
            "conditions": [
                test(evaluation, percent, SEED + archive_index * 100 + percent)
                for percent in FRACTIONS
            ],
        }
    document = json.dumps(report, indent=2, sort_keys=True, allow_nan=False) + "\n"
    args.output.write_text(document, encoding="utf-8")
    print(document, end="")


if __name__ == "__main__":
    main()
