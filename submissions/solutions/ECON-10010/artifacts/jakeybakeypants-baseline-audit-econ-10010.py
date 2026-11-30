#!/usr/bin/env python3
"""Audit the BKK consumption-correlation target with a matched WDI panel."""

import hashlib
import itertools
import json
import math
import statistics
from pathlib import Path
from urllib.request import urlopen


COUNTRY_GROUPS = {
    "g7": ("CAN", "DEU", "FRA", "GBR", "ITA", "JPN", "USA"),
    "external": ("AUS", "CHE", "DNK", "NOR", "NZL", "SWE"),
}
WINDOWS = {
    "development": ("g7", 1991, 2007),
    "temporal_holdout": ("g7", 2008, 2024),
    "geographic_holdout": ("external", 1991, 2007),
    "joint_holdout": ("external", 2008, 2024),
}
INDICATORS = {"output": "NY.GDP.PCAP.KD", "consumption": "NE.CON.PRVT.PC.KD"}
COUNTRIES = sorted(itertools.chain.from_iterable(COUNTRY_GROUPS.values()))
URL = (
    "https://api.worldbank.org/v2/country/"
    + ";".join(COUNTRIES)
    + "/indicator/"
    + ";".join(INDICATORS.values())
    + "?source=2&date=1990:2024&format=json&per_page=2000"
)
RESULTS_PATH = Path(__file__).with_name("jakeybakeypants-baseline-results-econ-10010.json")


def fetch_panel():
    with urlopen(URL, timeout=30) as response:
        metadata, observations = json.load(response)
    if int(metadata["pages"]) != 1:
        raise ValueError("Expected all input observations in one API page.")

    panel = {}
    for row in observations:
        key = (row["indicator"]["id"], row["countryiso3code"], int(row["date"]))
        if key in panel:
            raise ValueError(f"Duplicate input observation: {key}")
        value = row["value"]
        if value is None or not math.isfinite(value) or value <= 0:
            raise ValueError(f"Expected a finite positive observation: {key}")
        panel[key] = value

    expected = set(itertools.product(INDICATORS.values(), COUNTRIES, range(1990, 2025)))
    if panel.keys() != expected:
        raise ValueError("WDI observations do not form the prespecified balanced panel.")
    canonical_input = json.dumps(sorted(panel.items()), separators=(",", ":")).encode()
    return panel, metadata["lastupdated"], hashlib.sha256(canonical_input).hexdigest()


def summarize(panel, countries, start, end):
    sample = {"log_levels": {}, "log_growth": {}}
    for variable, indicator in INDICATORS.items():
        for country in countries:
            levels = [math.log(panel[indicator, country, year]) for year in range(start - 1, end + 1)]
            sample["log_levels"][variable, country] = levels[1:]
            sample["log_growth"][variable, country] = [b - a for a, b in itertools.pairwise(levels)]

    correlations = {}
    for left, right in itertools.combinations(countries, 2):
        corr = {
            transform: {
                variable: statistics.correlation(series[variable, left], series[variable, right])
                for variable in INDICATORS
            }
            for transform, series in sample.items()
        }
        correlations[f"{left}-{right}"] = {
            transform: {
                **values,
                "output_minus_consumption": values["output"] - values["consumption"],
            }
            for transform, values in corr.items()
        }

    moments = {
        transform: {
            "mean_pair_output_correlation": round(statistics.fmean(row[transform]["output"] for row in correlations.values()), 6),
            "mean_pair_consumption_correlation": round(statistics.fmean(row[transform]["consumption"] for row in correlations.values()), 6),
            "mean_output_minus_consumption": round(statistics.fmean(row[transform]["output_minus_consumption"] for row in correlations.values()), 6),
            "pairs_with_output_correlation_above_consumption": sum(row[transform]["output_minus_consumption"] > 0 for row in correlations.values()),
        }
        for transform in sample
    }
    reversals = [
        pair
        for pair, row in correlations.items()
        if row["log_levels"]["output_minus_consumption"] * row["log_growth"]["output_minus_consumption"] < 0
    ]
    return {
        "countries": countries,
        "first_endpoint_year": start,
        "last_endpoint_year": end,
        "annual_observations_per_pair": end - start + 1,
        "country_pairs": len(correlations),
        **moments,
        "ranking_reversals": len(reversals),
        "pairs_with_ranking_reversals": reversals,
        "pair_correlations": {
            pair: {
                transform: {name: round(value, 6) for name, value in row[transform].items()}
                for transform in sample
            }
            for pair, row in correlations.items()
        },
    }


def main():
    panel, last_updated, digest = fetch_panel()
    report = {
        "problem_id": "ECON-10010",
        "source_url": URL,
        "source_last_updated": last_updated,
        "normalized_observations_sha256": digest,
        "observation_count": len(panel),
        "wdi_indicator_ids": INDICATORS,
        "method": "Within each cell and variable, Pearson correlations across all unordered country pairs use matched annual endpoints. Growth is ln(x[t]) - ln(x[t-1]); level uses ln(x[t]). Pairs receive equal weight.",
        "cells": {
            name: summarize(panel, COUNTRY_GROUPS[group], start, end)
            for name, (group, start, end) in WINDOWS.items()
        },
    }
    output = json.dumps(report, indent=2, allow_nan=False) + "\n"
    RESULTS_PATH.write_text(output, encoding="utf-8")
    print(output, end="")


if __name__ == "__main__":
    main()
