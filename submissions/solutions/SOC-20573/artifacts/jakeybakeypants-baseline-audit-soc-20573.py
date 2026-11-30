#!/usr/bin/env python3
"""Compare World Bank informal output estimates and ILO informal employment."""

import argparse
from collections import defaultdict
import csv
import hashlib
import io
from itertools import combinations
import json
import math
from pathlib import Path
import re
import statistics
from urllib.request import urlopen


ROOT_URL = "https://data360files.worldbank.org/data360-data/data/WB_INFECDB"
FILE_SHA256 = {
    "DGE_P": "350fc0016f2d97d96ad391358bf00735c01f023bfb3fe96d774d278fb05f6b49",
    "MIMIC_P": "3d4cbbd2a1ad4062067ab18ca03e6d1846cb3e173cdff02c3b2302fbf741b363",
    "INFEMP_P": "031bd7b75dba923a0a29a90b0f9f9d8ecda4defcb0c425e9e87ad47e3aa835af",
}
DIMENSIONS = {
    "FREQ": "A", "SEX": "_T", "AGE": "_T", "URBANISATION": "_T",
    "UNIT_MEASURE": "PT", "UNIT_MULT": "0", "COMP_BREAKDOWN_1": "_Z",
    "COMP_BREAKDOWN_2": "_Z", "COMP_BREAKDOWN_3": "_Z",
}
FIRST_YEAR = 2005
SPLIT_YEAR = 2015
LAST_YEAR = 2019


def load_series(code):
    identifier = f"WB_INFECDB_{code}"
    url = f"{ROOT_URL}/{identifier}.csv"
    with urlopen(url, timeout=45) as response:
        raw = response.read()
    checksum = hashlib.sha256(raw).hexdigest()
    if checksum != FILE_SHA256[code]:
        raise ValueError(f"Data360 vintage changed for {identifier}")
    values = {}
    countries = {}
    seen = set()
    labels = set()
    stream = io.StringIO(raw.decode("utf-8-sig"), newline="")
    for row in csv.DictReader(stream):
        if row["INDICATOR"] != identifier or any(row[key] != value for key, value in DIMENSIONS.items()):
            continue
        country_id = row["REF_AREA"]
        if not re.fullmatch(r"[A-Z]{3}", country_id):
            raise ValueError(f"Unexpected geography {country_id!r} in {identifier}")
        year = int(row["TIME_PERIOD"])
        key = (country_id, year)
        if key in seen:
            raise ValueError(f"Duplicate country-year in {identifier}: {key}")
        seen.add(key)
        countries[country_id] = row["REF_AREA_LABEL"]
        labels.add(row["INDICATOR_LABEL"])
        if row["OBS_STATUS"] == "A":
            value = float(row["OBS_VALUE"])
            if not math.isfinite(value) or value < 0 or (code == "INFEMP_P" and value > 100):
                raise ValueError(f"Invalid observation in {identifier}: {key}")
            values[key] = value
        elif row["OBS_STATUS"] != "O" or row["OBS_VALUE"]:
            raise ValueError(f"Unexpected observation status in {identifier}: {key}")
    if len(labels) != 1 or not values:
        raise ValueError(f"Unexpected coverage or labels in {identifier}")
    return values, countries, {"url": url, "sha256": checksum, "label": labels.pop()}


def percent_gap(left, right):
    differences = [a - b for a, b in zip(left, right, strict=True)]
    return {
        "pearson_r": statistics.correlation(left, right),
        "mean_left_minus_right": statistics.mean(differences),
        "mean_absolute_numeric_gap": statistics.mean(abs(value) for value in differences),
        "country_years_gap_over_10": sum(abs(value) > 10 for value in differences),
    }


def country_is_held_out(code):
    return int.from_bytes(hashlib.sha256(code.encode("ascii")).digest(), "big") % 4 == 0


def split_panel(keys):
    split = {"development": [], "temporal_holdout": [], "geographic_holdout": [], "joint_holdout": []}
    for key in keys:
        country, year = key
        late = year >= SPLIT_YEAR
        geographical = country_is_held_out(country)
        label = {
            (False, False): "development", (True, False): "temporal_holdout",
            (False, True): "geographic_holdout", (True, True): "joint_holdout",
        }[late, geographical]
        split[label].append(key)
    return split


def country_macro_mae(keys, predictions, targets):
    grouped_errors = defaultdict(list)
    for key, predicted, target in zip(keys, predictions, targets, strict=True):
        grouped_errors[key[0]].append(abs(predicted - target))
    return statistics.mean(statistics.mean(errors) for errors in grouped_errors.values())


def comparator_scores(splits, series):
    develop = splits["development"]
    development_workers = [series["INFEMP_P"][key] for key in develop]
    affine = {}
    medians = {}
    for code in ("DGE_P", "MIMIC_P"):
        targets = [series[code][key] for key in develop]
        affine[code] = statistics.linear_regression(development_workers, targets)
        medians[code] = statistics.median(targets)
    baselines = {}
    for label, keys in splits.items():
        output = {}
        predictions = {}
        key_set = set(keys)
        adjacent = [key for key in keys if (key[0], key[1] - 1) in key_set]
        for code in ("DGE_P", "MIMIC_P"):
            target = [series[code][key] for key in keys]
            worker_share = [series["INFEMP_P"][key] for key in keys]
            slope, intercept = affine[code]
            predictions[code] = [slope * share + intercept for share in worker_share]
            target_changes = [
                series[code][key] - series[code][key[0], key[1] - 1] for key in adjacent
            ]
            affine_changes = [
                slope * (series["INFEMP_P"][key] - series["INFEMP_P"][key[0], key[1] - 1])
                for key in adjacent
            ]
            output[code] = {
                "employment_substitution_mae": country_macro_mae(keys, worker_share, target),
                "training_median_mae": country_macro_mae(keys, [medians[code]] * len(keys), target),
                "training_affine_mae": country_macro_mae(keys, predictions[code], target),
                "zero_change_mae": country_macro_mae(adjacent, [0] * len(adjacent), target_changes),
                "affine_change_mae": country_macro_mae(adjacent, affine_changes, target_changes),
            }
        gaps = [series["MIMIC_P"][key] - series["DGE_P"][key] for key in keys]
        predicted_gaps = [b - a for a, b in zip(predictions["DGE_P"], predictions["MIMIC_P"], strict=True)]
        baselines[label] = {
            "country_years": len(keys),
            "within_cell_adjacent_year_changes": len(adjacent),
            "countries": sorted({key[0] for key in keys}),
            "by_output_label": output,
            "affine_gap_mae": country_macro_mae(keys, predicted_gaps, gaps),
            "identical_outputs_gap_mae": country_macro_mae(keys, [0] * len(keys), gaps),
        }
    return baselines


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--output", type=Path,
        default=Path(__file__).with_name("jakeybakeypants-baseline-results-soc-20573.json"),
    )
    args = parser.parse_args()
    series, names, sources = {}, {}, {}
    for code in FILE_SHA256:
        series[code], countries, sources[code] = load_series(code)
        names.update(countries)
    keys = sorted(set.intersection(*(set(table) for table in series.values())))
    keys = [key for key in keys if FIRST_YEAR <= key[1] <= LAST_YEAR]
    splits = split_panel(keys)
    levels = {}
    changes = {}
    key_set = set(keys)
    changes_keys = [key for key in keys if (key[0], key[1] - 1) in key_set]
    for left, right in combinations(series, 2):
        label = f"{left}_vs_{right}"
        levels[label] = percent_gap(
            [series[left][key] for key in keys], [series[right][key] for key in keys]
        )
        differences = [
            [series[code][key] - series[code][key[0], key[1] - 1] for key in changes_keys]
            for code in (left, right)
        ]
        changes[label] = percent_gap(*differences)
    examples = [
        {"economy": names[code], "area": code, "year": year,
         **{name: values[code, year] for name, values in series.items()}}
        for code, year in (("IDN", 2019), ("MMR", 2019))
    ]
    report = {
        "problem_id": "SOC-20573",
        "sources": sources,
        "method": {
            "sample": f"Complete-case country/year intersection of the three Data360 indicators, {FIRST_YEAR}–{LAST_YEAR}",
            "unit_note": "DGE and MIMIC are % of official GDP; INFEMP is % of total employment",
            "changes": "Consecutive-year differences only where both endpoints are complete cases",
            "splits": f"Years before {SPLIT_YEAR} are development-era; modulo-four SHA-256 residue zero holds out an economy",
            "comparators": "Training-only median and OLS mapping from employment to each published output label",
        },
        "key_numbers": {
            "country_years": len(keys),
            "countries": len({key[0] for key in keys}),
            "adjacent_year_changes": len(changes_keys),
            "paired_levels": levels,
            "paired_changes": changes,
            "examples": examples,
            "benchmark_cells": comparator_scores(splits, series),
        },
    }
    serialized = json.dumps(report, indent=2, allow_nan=False) + "\n"
    args.output.write_text(serialized, encoding="utf-8")
    print(serialized, end="")


if __name__ == "__main__":
    main()
