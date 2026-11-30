#!/usr/bin/env python3
"""Download WDI real effective exchange rates and test one-moment PPP controls."""

import argparse
import hashlib
import json
import math
from pathlib import Path
import statistics
from urllib.request import urlopen


INDICATOR = "PX.REX.REER"
CALIBRATION_COUNTRIES = ("AUS", "CAN", "CHE", "GBR", "JPN", "NOR", "SWE", "USA")
HELD_OUT_COUNTRIES = ("CHL", "CZE", "ISL", "MEX", "NZL", "ZAF")
EARLY = (1991, 2007)
LATE = (2008, 2024)
PERSISTENCE_TOLERANCE = 0.08
VOLATILITY_RELATIVE_TOLERANCE = 0.20
PERSISTENCE_CONTROL_SCALE = 0.01


def fetch_panel():
    countries = ";".join(sorted(CALIBRATION_COUNTRIES + HELD_OUT_COUNTRIES))
    url = (
        f"https://api.worldbank.org/v2/country/{countries}/indicator/{INDICATOR}"
        f"?source=2&date={EARLY[0]}:{LATE[1]}&format=json&per_page=1000"
    )
    with urlopen(url, timeout=45) as response:
        metadata, rows = json.load(response)
    if int(metadata["pages"]) != 1 or int(metadata["total"]) != len(rows):
        raise ValueError("Incomplete WDI API response")

    expected = {
        (country, year)
        for country in CALIBRATION_COUNTRIES + HELD_OUT_COUNTRIES
        for year in range(EARLY[0], LATE[1] + 1)
    }
    values = {}
    for row in rows:
        key = (row["countryiso3code"], int(row["date"]))
        value = row["value"]
        if (
            row["indicator"]["id"] != INDICATOR
            or key in values
            or key not in expected
            or not isinstance(value, (int, float))
            or not math.isfinite(value)
            or value <= 0
        ):
            raise ValueError(f"Invalid or duplicated WDI observation: {key}")
        values[key] = float(value)
    if set(values) != expected:
        raise ValueError(f"Missing WDI observations: {sorted(expected - values.keys())}")

    canonical = json.dumps(
        [(country, year, value) for (country, year), value in sorted(values.items())],
        separators=(",", ":"),
    ).encode()
    provenance = {
        "url": url,
        "provider_last_updated": metadata["lastupdated"],
        "observations": len(values),
        "observation_sha256": hashlib.sha256(canonical).hexdigest(),
    }
    return values, provenance


def mean_volatility(paths):
    return statistics.mean(
        statistics.stdev([current - prior for prior, current in zip(path, path[1:])])
        for path in paths
    )


def pooled_ar1(paths):
    lagged_deviations = []
    current_deviations = []
    for path in paths:
        lagged, current = path[:-1], path[1:]
        lagged_mean = statistics.mean(lagged)
        current_mean = statistics.mean(current)
        lagged_deviations.extend(value - lagged_mean for value in lagged)
        current_deviations.extend(value - current_mean for value in current)
    denominator = math.fsum(value * value for value in lagged_deviations)
    if denominator == 0:
        raise ValueError("Undefined AR(1) slope for constant paths")
    return math.fsum(
        lagged * current
        for lagged, current in zip(lagged_deviations, current_deviations)
    ) / denominator


def summarize(paths):
    phi = pooled_ar1(paths)
    return {
        "mean_country_annual_change_sd_log_points": mean_volatility(paths),
        "pooled_country_intercept_ar1": phi,
        "ar1_implied_half_life_years_if_0_lt_phi_lt_1": (
            math.log(0.5) / math.log(phi) if 0 < phi < 1 else None
        ),
    }


def compare(candidate, observed):
    sd_key = "mean_country_annual_change_sd_log_points"
    phi_key = "pooled_country_intercept_ar1"
    volatility_error = abs(candidate[sd_key] / observed[sd_key] - 1)
    persistence_error = abs(candidate[phi_key] - observed[phi_key])
    volatility_pass = volatility_error <= VOLATILITY_RELATIVE_TOLERANCE
    persistence_pass = persistence_error <= PERSISTENCE_TOLERANCE
    return {
        "relative_volatility_error": volatility_error,
        "absolute_persistence_error": persistence_error,
        "volatility_pass": volatility_pass,
        "persistence_pass": persistence_pass,
        "joint_pass": volatility_pass and persistence_pass,
    }


def cell(values, countries, years):
    first, last = years
    paths = [
        [100 * math.log(values[country, year]) for year in range(first, last + 1)]
        for country in countries
    ]
    observed = summarize(paths)
    shrunken = [
        [(value - statistics.mean(path)) * PERSISTENCE_CONTROL_SCALE for value in path]
        for path in paths
    ]
    # Every alternating path has phi = -1. Scale it to preserve each
    # observed country's sample SD of annual changes exactly.
    alternating = []
    for path in paths:
        unit = [1.0 if index % 2 == 0 else -1.0 for index in range(len(path))]
        unit_sd = mean_volatility([unit])
        amplitude = mean_volatility([path]) / unit_sd
        alternating.append([amplitude * value for value in unit])

    persistence_only = summarize(shrunken)
    volatility_only = summarize(alternating)
    persistence_scores = compare(persistence_only, observed)
    volatility_scores = compare(volatility_only, observed)
    if not math.isclose(persistence_scores["absolute_persistence_error"], 0, abs_tol=1e-10):
        raise ValueError("Shrinking the log index changed the AR(1) slope")
    if not math.isclose(volatility_scores["relative_volatility_error"], 0, abs_tol=1e-10):
        raise ValueError("Alternating path did not match the observed volatility")
    if persistence_scores["joint_pass"] or volatility_scores["joint_pass"]:
        raise ValueError("One of the negative controls passed both criteria")

    return {
        "countries": countries,
        "years_inclusive": years,
        "country_years": len(paths) * (last - first + 1),
        "within_window_transitions": len(paths) * (last - first),
        "observed": observed,
        "persistence_only": {"moments": persistence_only, "scores": persistence_scores},
        "volatility_only": {"moments": volatility_only, "scores": volatility_scores},
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--output",
        type=Path,
        default=Path(__file__).with_name("jakeybakeypants-baseline-results-econ-10011.json"),
        help="Destination for the JSON report",
    )
    args = parser.parse_args()
    values, provenance = fetch_panel()
    report = {
        "problem_id": "ECON-10011",
        "source": provenance,
        "design": {
            "input": "annual WDI real effective exchange rate index, transformed to 100*ln(index)",
            "volatility": "unweighted mean of country sample SDs of within-window annual changes",
            "persistence": "pooled AR(1) slope on within-window adjacent levels with country intercepts",
            "relative_volatility_tolerance": VOLATILITY_RELATIVE_TOLERANCE,
            "absolute_ar1_tolerance": PERSISTENCE_TOLERANCE,
            "persistence_control_scale": PERSISTENCE_CONTROL_SCALE,
            "controls": "deliberately invalid transformations of the observed paths, not fitted models",
        },
        "cells": {
            "calibration": cell(values, CALIBRATION_COUNTRIES, EARLY),
            "temporal_holdout": cell(values, CALIBRATION_COUNTRIES, LATE),
            "geographic_holdout": cell(values, HELD_OUT_COUNTRIES, EARLY),
            "joint_holdout": cell(values, HELD_OUT_COUNTRIES, LATE),
        },
    }
    serialized = json.dumps(report, indent=2, allow_nan=False) + "\n"
    args.output.write_text(serialized, encoding="utf-8")
    print(serialized, end="")


if __name__ == "__main__":
    main()
