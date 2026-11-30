#!/usr/bin/env python3
"""Audit level substitution and forecasting baselines on a fixed WDI panel."""
import argparse
import hashlib
import json
import math
from pathlib import Path
import statistics
from urllib.request import Request, urlopen

ECONOMIES = (
    "ARG", "AUS", "BRA", "CAN", "CHN", "DEU", "FRA", "GBR", "IDN", "IND",
    "ITA", "JPN", "KOR", "MEX", "RUS", "SAU", "TUR", "USA", "ZAF",
)
GEOGRAPHIC_HOLDOUT = ("AUS", "CHN", "IDN", "IND", "JPN", "KOR")
TARGETS = {
    "real_gdp_per_capita": "NY.GDP.PCAP.PP.KD",
    "real_gdp_per_person_employed": "SL.GDP.PCAP.EM.KD",
}
AGE_SHARE = "SP.POP.65UP.TO.ZS"
INDICATORS = (AGE_SHARE, *TARGETS.values())
DEV_ORIGINS = (1996, 2000, 2004, 2008)
TEST_ORIGINS = (2016, 2020)
HORIZON = 4
URL = (
    "https://api.worldbank.org/v2/country/"
    + ";".join(ECONOMIES)
    + "/indicator/"
    + ";".join(INDICATORS)
    + "?source=2&date=1991:2024&format=json&per_page=3000"
)
OUTPUT = Path(__file__).with_name("jakeybakeypants-baseline-results-soc-20628.json")


def load_panel(response):
    metadata, rows = response
    if int(metadata["pages"]) != 1 or len(rows) != int(metadata["total"]):
        raise ValueError("Expected a complete single-page World Development Indicators response")
    panel = {}
    for row in rows:
        key = (row["countryiso3code"], int(row["date"]), row["indicator"]["id"])
        if key in panel:
            raise ValueError(f"Duplicate observation: {key}")
        value = row["value"]
        if value is None or not math.isfinite(value) or value <= 0:
            raise ValueError(f"Missing or invalid observation: {key}")
        panel[key] = value
    expected = {
        (country, year, indicator)
        for country in ECONOMIES
        for year in range(1991, 2025)
        for indicator in INDICATORS
    }
    if panel.keys() != expected:
        raise ValueError(f"Unexpected panel coverage: {expected ^ panel.keys()}")
    digest_input = json.dumps(
        [(*key, panel[key]) for key in sorted(panel)], separators=(",", ":"), allow_nan=False
    )
    return panel, hashlib.sha256(digest_input.encode()).hexdigest()


def annual_growth(panel, country, end, indicator):
    start = panel[country, end - HORIZON, indicator]
    return 100 / HORIZON * math.log(panel[country, end, indicator] / start)


def observations(panel, countries, origins, indicator):
    # All predictor reference years precede the forecast origin.
    return [
        (
            annual_growth(panel, country, year - 1, indicator),
            panel[country, year - 1, AGE_SHARE] - panel[country, year - 5, AGE_SHARE],
            annual_growth(panel, country, year + HORIZON, indicator),
        )
        for country in countries
        for year in origins
    ]


def fit_forecasts(training):
    lag, age, actual = zip(*training)
    lag_slope, lag_intercept = statistics.linear_regression(lag, actual)
    age_slope, age_intercept = statistics.linear_regression(lag, age)
    # Residualize age change against lagged growth to fit the two-predictor OLS.
    age_residual = [
        value - (age_intercept + age_slope * previous) for previous, value in zip(lag, age)
    ]
    outcome_residual = [
        value - (lag_intercept + lag_slope * previous) for previous, value in zip(lag, actual)
    ]
    partial_age_slope, _ = statistics.linear_regression(age_residual, outcome_residual)
    pooled_mean = statistics.mean(actual)
    return {
        "training_mean": lambda previous, older: pooled_mean,
        "lagged_growth_ols": lambda previous, older: lag_intercept + lag_slope * previous,
        "lagged_growth_plus_age_change_ols": lambda previous, older: (
            lag_intercept + lag_slope * previous
            + partial_age_slope * (older - (age_intercept + age_slope * previous))
        ),
    }


def score_forecasts(models, testing):
    return {
        name: round(statistics.mean(
            abs(actual - forecast(previous, age)) for previous, age, actual in testing
        ), 8)
        for name, forecast in models.items()
    }


def analyze(panel, indicator):
    ages_2024 = [panel[country, 2024, AGE_SHARE] for country in ECONOMIES]
    log_output_2024 = [math.log(panel[country, 2024, indicator]) for country in ECONOMIES]
    development = tuple(country for country in ECONOMIES if country not in GEOGRAPHIC_HOLDOUT)
    result = {
        "pearson_share_vs_log_output_level_2024": round(
            statistics.correlation(ages_2024, log_output_2024), 8
        ),
        "same_window_change_comparison": {},
    }
    for start, end in ((2015, 2019), (2020, 2024)):
        share_changes = [
            panel[country, end, AGE_SHARE] - panel[country, start, AGE_SHARE]
            for country in ECONOMIES
        ]
        growth = [annual_growth(panel, country, end, indicator) for country in ECONOMIES]
        result["same_window_change_comparison"][f"{start}_{end}"] = {
            "pearson_share_change_vs_output_growth": round(statistics.correlation(share_changes, growth), 8),
            "countries_with_rising_share_and_positive_growth": sum(
                older > 0 and output > 0 for older, output in zip(share_changes, growth)
            ),
        }
    models = fit_forecasts(observations(panel, development, DEV_ORIGINS, indicator))
    for label, countries in (("temporal", development), ("geographic_and_temporal", GEOGRAPHIC_HOLDOUT)):
        testing = observations(panel, countries, TEST_ORIGINS, indicator)
        result[label] = {
            "country_origins": len(testing),
            "mae_log_percentage_points_per_year": score_forecasts(models, testing),
        }
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path, help="Use a previously downloaded WDI API response")
    parser.add_argument("--output", type=Path, default=OUTPUT)
    args = parser.parse_args()
    if args.input is None:
        request = Request(URL, headers={"User-Agent": "UnsolvedScience-SOC-20628/1.0"})
        with urlopen(request, timeout=30) as response:
            source = json.load(response)
    else:
        source = json.loads(args.input.read_text(encoding="utf-8"))
    panel, digest = load_panel(source)
    report = {
        "problem_id": "SOC-20628",
        "source": URL,
        "source_last_updated": source[0]["lastupdated"],
        "source_observations_normalized_sha256": digest,
        "countries": list(ECONOMIES),
        "geographic_holdout": list(GEOGRAPHIC_HOLDOUT),
        "development_origins": list(DEV_ORIGINS),
        "test_origins": list(TEST_ORIGINS),
        "horizon_years": HORIZON,
        "key_numbers": {
            name: analyze(panel, indicator) for name, indicator in TARGETS.items()
        },
    }
    output = json.dumps(report, indent=2, sort_keys=True, allow_nan=False) + "\n"
    args.output.write_text(output, encoding="utf-8")
    print(output, end="")


if __name__ == "__main__":
    main()
