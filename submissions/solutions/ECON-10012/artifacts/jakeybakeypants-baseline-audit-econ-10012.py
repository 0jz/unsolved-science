"""Measure a contemporaneous target-component leak in real FX evaluation."""
import hashlib
import json
import math
from pathlib import Path
from statistics import mean
from urllib.request import urlopen

FX = "PA.NUS.FCRF"
CPI = "FP.CPI.TOTL"
GDP = "NY.GDP.MKTP.KD.ZG"
DEV = ("AUS", "CAN", "GBR", "JPN")
GEOGRAPHY = ("CHE", "NOR", "NZL", "SWE")
SOURCE = (
    f"https://api.worldbank.org/v2/country/{';'.join((*DEV, *GEOGRAPHY, 'USA'))}"
    f"/indicator/{FX};{CPI};{GDP}?source=2&date=1996:2024&format=json&per_page=2000"
)
OUTPUT = Path(__file__).with_name("jakeybakeypants-baseline-results-econ-10012.json")


def load_panel():
    with urlopen(SOURCE, timeout=45) as response:
        meta, records = json.load(response)
    if int(meta["pages"]) != 1:
        raise ValueError("Expected one complete World Bank response page")
    panel = {}
    for row in records:
        key = (row["countryiso3code"], int(row["date"]), row["indicator"]["id"])
        value = row["value"]
        if value is None:
            continue
        if key in panel or not math.isfinite(value):
            raise ValueError(f"Invalid or duplicate WDI value: {key}")
        panel[key] = value
    return meta["lastupdated"], panel


def features_and_targets(panel, countries, first, last):
    for country in countries:
        def change(code, year, place):
            return 100 * math.log(panel[place, year, code] / panel[place, year - 1, code])

        for year in range(first, last + 1):
            nominal_change = change(FX, year, country)
            relative_inflation = change(CPI, year, "USA") - change(CPI, year, country)
            # Use year t-2 relative GDP growth to approximate publication delays.
            lagged_growth = panel[country, year - 2, GDP] - panel["USA", year - 2, GDP]
            yield [country, year, nominal_change + relative_inflation, nominal_change, lagged_growth]


def fit(rows, feature_index):
    values = [row[feature_index] for row in rows]
    targets = [row[2] for row in rows]
    center_x, center_y = mean(values), mean(targets)
    slope = sum((x - center_x) * (y - center_y) for x, y in zip(values, targets)) / sum(
        (x - center_x) ** 2 for x in values
    )
    return center_y - slope * center_x, slope


def score(rows, lagged_fit, leaky_fit):
    residuals = {
        "no_change": [row[2] for row in rows],
        "lagged_relative_gdp": [row[2] - (lagged_fit[0] + lagged_fit[1] * row[4]) for row in rows],
        "oracle_same_year_nominal_fx": [
            row[2] - (leaky_fit[0] + leaky_fit[1] * row[3]) for row in rows
        ],
    }
    return {
        name: {
            "n": len(errors),
            "rmse_log_pct": round(math.sqrt(mean(x * x for x in errors)), 6),
            "mae_log_pct": round(mean(map(abs, errors)), 6),
        }
        for name, errors in residuals.items()
    }


def main():
    vintage, panel = load_panel()
    groups = {
        "development": list(features_and_targets(panel, DEV, 1998, 2010)),
        "time_holdout": list(features_and_targets(panel, DEV, 2011, 2024)),
        "country_and_time_holdout": list(features_and_targets(panel, GEOGRAPHY, 2011, 2024)),
    }
    lagged_fit = fit(groups["development"], 4)
    leaky_fit = fit(groups["development"], 3)
    metrics = {
        name: score(rows, lagged_fit, leaky_fit)
        for name, rows in groups.items()
    }
    normalized = [[*key, value] for key, value in sorted(panel.items())]
    report = {
        "problem_id": "ECON-10012",
        "source": SOURCE,
        "wdi_lastupdated": vintage,
        "normalized_input_sha256": hashlib.sha256(
            json.dumps(normalized, separators=(",", ":"), allow_nan=False).encode()
        ).hexdigest(),
        "columns": ["country", "year", "real_fx_change", "nominal_fx_change", "lagged_gdp_gap"],
        "evaluation_rows": groups,
        "ols_coefficients_intercept_then_slope": {
            "lagged_relative_gdp": lagged_fit,
            "oracle_same_year_nominal_fx": leaky_fit,
        },
        "key_numbers": metrics,
    }
    OUTPUT.write_text(json.dumps(report, indent=2, allow_nan=False) + "\n", encoding="utf-8")
    print(OUTPUT)


if __name__ == "__main__":
    main()
