#!/usr/bin/env python3
"""Compare endpoint contrasts with factorial interactions in English judgments."""
import argparse
from collections import defaultdict
import csv
import hashlib
import io
import json
import math
from pathlib import Path
from statistics import mean
from urllib.request import Request, urlopen

SOURCE = "https://people.umass.edu/bwdillon/files/linguist-609-2020/Data/Sprouseetal_2012_Data.csv"
SHA256 = "f93c4d1ba8c550ffe0258ef217e43b45f322a6664e3d903034da32eee2148dcd"
SUBDESIGNS = ("adj", "np", "sub", "wh")
CELLS = {
    ("non", "matrix"): "non_short",
    ("non", "embedded"): "non_long",
    ("island", "matrix"): "island_short",
    ("island", "embedded"): "island_long",
}
OUTPUT = Path(__file__).with_name("jakeybakeypants-baseline-results-hum-20061.json")


def load_trials(content):
    if hashlib.sha256(content).hexdigest() != SHA256:
        raise ValueError("CSV checksum does not match the pinned release")
    document = io.StringIO(content.decode("utf-8-sig"), newline="")
    reader = csv.reader(document)
    for _ in range(5):
        next(reader)
    rows = csv.DictReader(document)
    participants_by_list = defaultdict(set)
    participant_list = {}
    votes = defaultdict(list)
    trial_keys = set()
    item_ids = defaultdict(set)
    for row in rows:
        subdesign = row["subdesign"]
        if subdesign not in SUBDESIGNS:
            continue
        subject, survey = int(row["subject"]), int(row["survey"])
        cell = CELLS[row["structure"], row["distance"]]
        item = row["item"]
        score = float(row["zscores"])
        condition, list_id, version = item.rsplit(".", 2)
        if (
            int(list_id) != survey or version not in {"a", "b"} or condition != row["condition"]
            or not math.isfinite(score) or (subject, item) in trial_keys
        ):
            raise ValueError("Unexpected or duplicate rating")
        trial_keys.add((subject, item))
        if participant_list.setdefault(subject, survey) != survey:
            raise ValueError("Participant assigned to multiple lists")
        participants_by_list[survey].add(subject)
        item_ids[survey].add(item)
        votes[subject, subdesign, cell].append(score)
    if set(participants_by_list) != set(range(1, 9)) or len(participant_list) != 142:
        raise ValueError("Participant or list coverage differs from the released design")
    if len(votes) != len(participant_list) * len(SUBDESIGNS) * len(CELLS):
        raise ValueError("Missing participant-by-condition cells")
    if any(len(values) != 2 for values in votes.values()):
        raise ValueError("Expected two ratings per participant and condition")
    return votes, participants_by_list, item_ids


def panel_means(votes, participants):
    return {
        subdesign: {
            cell: mean(mean(votes[subject, subdesign, cell]) for subject in participants)
            for cell in CELLS.values()
        }
        for subdesign in SUBDESIGNS
    }


def additive_combined(cells):
    return cells["island_short"] + cells["non_long"] - cells["non_short"]


def describe(cells):
    extra = additive_combined(cells) - cells["island_long"]
    return {
        "condition_means_z": {name: round(value, 8) for name, value in cells.items()},
        "gross_drop_clean_short_to_long_island_z": round(cells["non_short"] - cells["island_long"], 8),
        "additional_factorial_penalty_z": round(extra, 8),
        "isolated_short_structure_cost_z": round(cells["non_short"] - cells["island_short"], 8),
        "isolated_nonisland_distance_cost_z": round(cells["non_short"] - cells["non_long"], 8),
    }


def evaluate(training, testing):
    output = {}
    for baseline_name in ("additive_controls", "four_cell_development_means"):
        interactions = []
        combined = []
        per_subdesign = {}
        for subdesign in SUBDESIGNS:
            develop, observed = training[subdesign], testing[subdesign]
            development_additive = additive_combined(develop)
            predicted_combined = (
                development_additive if baseline_name == "additive_controls" else develop["island_long"]
            )
            predicted_dd = development_additive - predicted_combined
            observed_dd = additive_combined(observed) - observed["island_long"]
            interactions.append(abs(predicted_dd - observed_dd))
            combined.append(abs(predicted_combined - observed["island_long"]))
            per_subdesign[subdesign] = {
                "predicted_long_island_mean_z": round(predicted_combined, 8),
                "predicted_additional_factorial_penalty_z": round(predicted_dd, 8),
                "absolute_long_island_error_z": round(combined[-1], 8),
                "absolute_factorial_penalty_error_z": round(interactions[-1], 8),
            }
        output[baseline_name] = {
            "mae_long_island_mean_z": round(mean(combined), 8),
            "mae_additional_factorial_penalty_z": round(mean(interactions), 8),
            "per_subdesign": per_subdesign,
        }
    return output


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path, help="Replay the pinned CSV")
    parser.add_argument("--output", type=Path, default=OUTPUT)
    args = parser.parse_args()
    if args.input is None:
        request = Request(SOURCE, headers={"User-Agent": "UnsolvedScience-HUM-20061/1.0"})
        with urlopen(request, timeout=30) as response:
            content = response.read()
    else:
        content = args.input.read_bytes()
    votes, lists, items = load_trials(content)
    training, new_readers, new_lists = [], [], []
    training_ids, heldout_ids = (1, 3, 5, 7), (2, 4, 6, 8)
    for survey in training_ids:
        for rank, subject in enumerate(sorted(lists[survey])):
            cohort = new_readers if rank % 5 == 0 else training
            cohort.append(subject)
    for survey in heldout_ids:
        new_lists.extend(sorted(lists[survey]))
    training_means = panel_means(votes, training)
    report = {
        "problem_id": "HUM-20061",
        "source": SOURCE,
        "source_sha256": SHA256,
        "subdesigns": list(SUBDESIGNS),
        "key_numbers": {
            "training_participants": len(training),
            "training_survey_lists": list(training_ids),
            "training_distinct_archived_item_ids": len(set().union(*(items[key] for key in training_ids))),
            "total_factorial_ratings": sum(map(len, votes.values())),
            "heldouts": {},
        },
    }
    for label, participants, surveys in (
        ("new_participants_seen_lists", new_readers, training_ids),
        ("new_lists_and_participants", new_lists, heldout_ids),
    ):
        observed = panel_means(votes, participants)
        report["key_numbers"]["heldouts"][label] = {
            "participants": len(participants),
            "survey_lists": list(surveys),
            "distinct_archived_item_ids": len(set().union(*(items[key] for key in surveys))),
            "observed": {subdesign: describe(cells) for subdesign, cells in observed.items()},
            "prediction_scores": evaluate(training_means, observed),
        }
    document = json.dumps(report, indent=2, sort_keys=True, allow_nan=False) + "\n"
    args.output.write_text(document, encoding="utf-8")
    print(document, end="")


if __name__ == "__main__":
    main()
