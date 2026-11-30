"""Enumerate unavoidable overlap in the proposed HUM-20004-B1 graft assay."""

import argparse
import csv
import hashlib
import io
import json
import tarfile
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import permutations
from math import prod
from pathlib import Path
from urllib.request import urlopen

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
FALSE_ALARM_LIMIT = Fraction(1, 10)
F1_TARGET = Fraction(65, 100)


def load_loci(name, directory):
    member, checksum = ARCHIVES[name]
    if directory is None:
        url = f"https://zenodo.org/records/1098058/files/{name}.tar?download=1"
        with urlopen(url, timeout=40) as response:
            data = response.read()
    else:
        data = (directory / f"{name}.tar").read_bytes()
    if hashlib.sha256(data).hexdigest() != checksum:
        raise ValueError(f"Archive checksum mismatch: {name}")
    with tarfile.open(fileobj=io.BytesIO(data), mode="r:*") as archive:
        with archive.extractfile(member) as stream:
            rows = csv.reader(io.TextIOWrapper(stream, encoding="utf-8-sig"))
            header = next(rows)
            loci = []
            for row in rows:
                if len(row) != len(header):
                    raise ValueError(f"Unexpected row width: {name}")
                readings = row[1:]
                if "NC" not in readings and len(set(readings)) > 1:
                    loci.append(readings)
    return loci


def overlap_by_cell(loci, width):
    witnesses = list(zip(*loci))
    alternative_counts = [len(set(readings)) - 1 for readings in loci]
    all_controls, matched_controls = Counter(), Counter()
    outcomes = defaultdict(lambda: defaultdict(Counter))
    scored = []
    empty_count = ambiguous_count = 0
    for start in range(len(loci) - width + 1):
        end = start + width
        signatures = [witness[start:end] for witness in witnesses]
        for primary_id, donor_id in permutations(range(len(witnesses)), 2):
            primary, donor = signatures[primary_id], signatures[donor_id]
            changed = tuple(start + i for i, (a, b) in enumerate(zip(primary, donor)) if a != b)
            group = primary_id, changed
            all_controls[group] += 1
            if not changed:
                empty_count += 1
            elif signatures.count(donor) > 1:
                ambiguous_count += 1
            else:
                # Under the paired control, these exact donor alterations each occur with
                # probability 1 / number of observed alternatives to the primary reading.
                scored.append(Fraction(1, prod(alternative_counts[i] for i in changed)))
                matched_controls[group] += 1
                outcome = tuple(donor[i - start] for i in changed)
                outcomes[group][outcome][donor_id] += 1
    scored_outcomes = []
    for group, alternatives in outcomes.items():
        per_draw = Fraction(1, prod(alternative_counts[i] for i in group[1]))
        for donors in alternatives.values():
            scored_outcomes.append((
                max(donors.values()), sum(donors.values()),
                all_controls[group] * per_draw, matched_controls[group] * per_draw,
            ))
    assert sum(observation[1] for observation in scored_outcomes) == len(scored)
    return sorted(scored), empty_count, ambiguous_count, scored_outcomes


def best_recall_under_budget(scored, budget):
    recall_count = Fraction(0)
    for probability in scored:
        allocated = min(Fraction(1), budget / probability)
        recall_count += allocated
        budget -= allocated * probability
        if not budget:
            break
    return recall_count / len(scored)


def min_cost_for_recall(scored, recall):
    count = recall * len(scored)
    whole = int(count)
    cost = sum(scored[:whole])
    if whole < len(scored):
        cost += (count - whole) * scored[whole]
    return cost


def decimal(value):
    return round(float(value), 8)


def oracle_false_alarm_at_target(outcomes, positives, denom, cost_column):
    """Minimum false alarms to attain target F1 given the clean recipient and true primary."""
    choices = []
    for observation in outcomes:
        tp, predicted = observation[:2]
        benefit = 2 * tp - F1_TARGET * predicted
        cost = observation[cost_column]
        if benefit > 0:
            choices.append((benefit / cost, benefit, cost))
    needed, spent = F1_TARGET * positives, Fraction(0)
    for _, benefit, cost in sorted(choices, reverse=True):
        fraction = min(Fraction(1), needed / benefit)
        spent += fraction * cost
        needed -= fraction * benefit
        if not needed:
            return decimal(spent / denom)
    return None


def evaluate(loci, percent):
    width = max(1, len(loci) * percent // 100)
    scored, empty, ambiguous, outcomes = overlap_by_cell(loci, width)
    total = len(scored) + empty + ambiguous
    recall_floor = F1_TARGET / (2 - F1_TARGET)
    recall_upper = best_recall_under_budget(scored, total * FALSE_ALARM_LIMIT)
    matched_recall_upper = best_recall_under_budget(scored, len(scored) * FALSE_ALARM_LIMIT)
    minimum_cost = min_cost_for_recall(scored, recall_floor)
    return {
        "tract_percentage": percent,
        "tract_width": width,
        "equally_likely_primary_donor_start_draws": total,
        "oracle_unique_changed_positives": len(scored),
        "no_reading_change_positives": empty,
        "ambiguous_changed_positives": ambiguous,
        "oracle_unique_with_identical_positive_and_null_distributions": scored.count(1),
        "fraction_oracle_unique_with_identical_distributions": decimal(Fraction(scored.count(1), len(scored))),
        "mean_exact_precopy_collision_probability_oracle_unique": decimal(sum(scored) / len(scored)),
        "min_all_null_false_alarm_at_target_f1": decimal(minimum_cost / total),
        "min_stratum_false_alarm_at_target_f1": decimal(minimum_cost / len(scored)),
        "max_recall_at_all_null_false_alarm_cap": decimal(recall_upper),
        "max_f1_at_all_null_false_alarm_cap": decimal(2 * recall_upper / (1 + recall_upper)),
        "max_f1_at_stratum_false_alarm_cap": decimal(2 * matched_recall_upper / (1 + matched_recall_upper)),
        "clean_recipient_oracle_min_all_null_false_alarm_at_target_f1": oracle_false_alarm_at_target(
            outcomes, len(scored), total, 2
        ),
        "clean_recipient_oracle_min_stratum_false_alarm_at_target_f1": oracle_false_alarm_at_target(
            outcomes, len(scored), len(scored), 3
        ),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive-dir", type=Path, help="Path containing the pinned .tar files")
    args = parser.parse_args()
    results = {}
    for name in ARCHIVES:
        complete = load_loci(name, args.archive_dir)
        evaluation = complete[len(complete) * 2 // 5:] if name == "Fournival" else complete
        results[name] = {str(percent): evaluate(evaluation, percent) for percent in (10, 25)}
    print(json.dumps({
        "method": "Exact enumeration before shared-kernel random edits, using the published B1 evaluation slices",
        "false_alarm_limit": decimal(FALSE_ALARM_LIMIT),
        "target_f1": decimal(F1_TARGET),
        "datasets": results,
    }, indent=2))


if __name__ == "__main__":
    main()
