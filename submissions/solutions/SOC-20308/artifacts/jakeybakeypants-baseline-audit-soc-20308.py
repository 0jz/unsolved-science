#!/usr/bin/env python3
"""Compare significance-only and effect-size evidence on OSC psychology replications."""

import argparse
from collections import Counter
import csv
from dataclasses import dataclass
import hashlib
import io
import json
import math
from pathlib import Path
import random
from statistics import NormalDist
from urllib.request import urlopen


DATA_URL = "https://osf.io/download/fgjvw/?version=2"
DATA_SHA256 = "4d87a2636181d8e31230422854cf0fabeaecd2f1b47a59627482c05a2b56d54d"
JOURNALS = {"JPSP": "development", "PS": "journal_holdout"}
MINIMUM_R = 0.10
MEANINGFUL_Z = math.atanh(MINIMUM_R)
EQUIVALENCE_MARGIN_Z = 0.20
Z95 = NormalDist().inv_cdf(0.975)
Z90 = NormalDist().inv_cdf(0.95)
SEED = 2030801
DRAWS_PER_CELL = 10_000
POWER_DESIGNS = ((600, 600), (600, 1200), (1200, 600))


@dataclass(frozen=True)
class Pair:
    study_id: str
    original_z: float
    replication_z: float
    original_df: float
    replication_df: float
    significant: bool


def load_rows():
    with urlopen(DATA_URL, timeout=60) as response:
        raw = response.read()
    if hashlib.sha256(raw).hexdigest() != DATA_SHA256:
        raise ValueError("OSC archive version 2 checksum mismatch")
    rows = list(csv.DictReader(io.StringIO(raw.decode("latin1"), newline="")))
    indexed_rows = [row for row in rows if row["Study Num"].isdigit()]
    ids = [int(row["Study Num"]) for row in indexed_rows]
    if ids != list(range(1, 168)):
        raise ValueError("Unexpected OSC study index")
    return indexed_rows


def effective_df(row, source):
    statistic = row[f"T_Test.Statistic..{source}."]
    if statistic == "r":
        if row["Study Num"] == "82":
            return float(row[f"T_df1..{source}."])
        return float(row[f"T_N..{source}."]) - 2
    if statistic == "t" or statistic == "F" and row[f"T_df1..{source}."] == "1":
        return float(row[f"T_df2..{source}."])
    raise ValueError("This statistic is outside the signed Fisher-z subset")


def comparable_pair(row):
    try:
        original_r = float(row["T_r..O."])
        replication_r = float(row["T_r..R."])
        original_df = effective_df(row, "O")
        replication_df = effective_df(row, "R")
        if not (
            0 < abs(original_r) < 1 and abs(replication_r) < 1
            and min(original_df, replication_df) > 1
            and math.isfinite(original_df) and math.isfinite(replication_df)
        ):
            return None
        orientation = math.copysign(1, original_r)
        return Pair(
            row["Study Num"],
            orientation * math.atanh(original_r),
            orientation * math.atanh(replication_r),
            original_df,
            replication_df,
            row["T_sign_R"] == "1",
        )
    except ValueError:
        return None


def standard_error(df):
    return 1 / math.sqrt(df - 1)


def equivalence_status(original_z, replication_z, difference_se):
    difference = replication_z - original_z
    lower, upper = difference - Z90 * difference_se, difference + Z90 * difference_se
    if lower > -EQUIVALENCE_MARGIN_Z and upper < EQUIVALENCE_MARGIN_Z:
        return "equivalent"
    if upper < -EQUIVALENCE_MARGIN_Z or lower > EQUIVALENCE_MARGIN_Z:
        return "incompatible"
    return "indeterminate"


def historical_counts(rows, pairs):
    equivalence = Counter()
    notable = []
    for pair in pairs:
        replication_se = standard_error(pair.replication_df)
        difference_se = math.hypot(standard_error(pair.original_df), replication_se)
        lower = pair.replication_z - Z95 * replication_se
        status = equivalence_status(pair.original_z, pair.replication_z, difference_se)
        meaningful = lower > MEANINGFUL_Z
        equivalence[status] += 1
        equivalence["meaningful_effect"] += meaningful
        equivalence["joint_pass"] += meaningful and status == "equivalent"
        if pair.significant:
            notable.append({
                "study_num": pair.study_id,
                "replication_r_oriented": math.tanh(pair.replication_z),
                "replication_r_95pct_lower": math.tanh(lower),
                "meaningful_effect": meaningful,
                "equivalence_status": status,
            })
    return {
        "archive_eligible": len(rows),
        "archive_significant": sum(row["T_sign_R"] == "1" for row in rows),
        "comparable_pairs": len(pairs),
        "comparable_significant": len(notable),
        "above_effect_floor": equivalence["meaningful_effect"],
        "equivalent": equivalence["equivalent"],
        "incompatible": equivalence["incompatible"],
        "indeterminate": equivalence["indeterminate"],
        "joint_pass": equivalence["joint_pass"],
        "significance_only_pass_rows": notable,
    }


def simulation_cell(rng, original_df, replication_df, original_truth, replication_truth):
    original_se = standard_error(original_df)
    replication_se = standard_error(replication_df)
    difference_halfwidth = Z90 * math.hypot(original_se, replication_se)
    significant = joint = 0
    for _ in range(DRAWS_PER_CELL):
        original = rng.gauss(original_truth, original_se)
        replication = rng.gauss(replication_truth, replication_se)
        lower = replication - Z95 * replication_se
        significant += lower > 0
        joint += (
            lower > MEANINGFUL_Z
            and abs(replication - original) + difference_halfwidth < EQUIVALENCE_MARGIN_Z
        )
    return significant, joint


def simulation(rng, designs):
    strong = math.atanh(0.30)
    scenarios = {
        "same_too_small": (MEANINGFUL_Z, MEANINGFUL_Z),
        "replication_weaker_boundary": (strong + EQUIVALENCE_MARGIN_Z, strong),
        "replication_stronger_boundary": (strong, strong + EQUIVALENCE_MARGIN_Z),
        "adequate_and_equal": (strong, strong),
    }
    results = {}
    for name, (original, replication) in scenarios.items():
        cells = []
        for first_df, second_df in designs:
            significant, joint = simulation_cell(rng, first_df, second_df, original, replication)
            cells.append({
                "original_df": first_df,
                "replication_df": second_df,
                "significance_only_passes": significant,
                "joint_passes": joint,
            })
        denominator = len(cells) * DRAWS_PER_CELL
        results[name] = {
            "significance_only_pass_rate": sum(cell["significance_only_passes"] for cell in cells) / denominator,
            "joint_pass_rate": sum(cell["joint_passes"] for cell in cells) / denominator,
            "minimum_cell_joint_pass_rate": min(cell["joint_passes"] for cell in cells) / DRAWS_PER_CELL,
            "maximum_cell_joint_pass_rate": max(cell["joint_passes"] for cell in cells) / DRAWS_PER_CELL,
        }
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--output", type=Path,
        default=Path(__file__).with_name("jakeybakeypants-baseline-results-soc-20308.json"),
    )
    args = parser.parse_args()
    eligible = [
        row for row in load_rows()
        if row["Discipline (O)"] == "Social"
        and row["T_sign_O"] == "1"
        and row["T_sign_R"] in {"0", "1"}
        and row["Journal (O)"] in JOURNALS
    ]
    counts = {}
    holdout_designs = []
    for journal, partition in JOURNALS.items():
        rows = [row for row in eligible if row["Journal (O)"] == journal]
        pairs = [pair for row in rows if (pair := comparable_pair(row)) is not None]
        counts[partition] = historical_counts(rows, pairs)
        if partition == "journal_holdout":
            holdout_designs = [(pair.original_df, pair.replication_df) for pair in pairs]
    counts["all"] = historical_counts(
        eligible, [pair for row in eligible if (pair := comparable_pair(row)) is not None]
    )
    rng = random.Random(SEED)
    report = {
        "problem_id": "SOC-20308",
        "data": {
            "name": "Open Science Collaboration Reproducibility Project: Psychology, rpp_data.csv",
            "version": 2,
            "url": DATA_URL,
            "sha256": DATA_SHA256,
        },
        "method": {
            "scope": "OSC social discipline rows with significant original and a known replication significance flag",
            "historical_significance": "Archived T_sign_R",
            "minimum_directional_r": MINIMUM_R,
            "equivalence_margin_fisher_z": EQUIVALENCE_MARGIN_Z,
            "orient_historical_effects": "Multiply both effects by the sign of the original estimate before comparison",
            "practical_evidence": "Lower directional 95% Fisher-z limit exceeds atanh(0.10)",
            "equivalence_evidence": "90% two-study Fisher-z difference interval lies strictly inside [-0.20, 0.20]",
            "simulation": "Independent normal Fisher-z estimates with archive-derived or prespecified effective degrees of freedom",
            "simulation_seed": SEED,
            "simulation_draws_per_design_scenario": DRAWS_PER_CELL,
            "high_precision_simulation_designs": POWER_DESIGNS,
        },
        "key_numbers": {
            "historical_counts": counts,
            "journal_holdout_simulation": simulation(rng, holdout_designs),
            "high_precision_simulation": simulation(rng, POWER_DESIGNS),
        },
    }
    serialized = json.dumps(report, indent=2, allow_nan=False) + "\n"
    args.output.write_text(serialized, encoding="utf-8")
    print(serialized, end="")


if __name__ == "__main__":
    main()
