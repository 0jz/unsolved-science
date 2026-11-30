"""Compare sector emissions with tourism arrival and night denominators."""
import hashlib
import itertools
import json
import math
from pathlib import Path
from urllib.parse import urlencode
from urllib.request import urlopen

API = "https://ec.europa.eu/eurostat/api/dissemination/statistics/1.0/data/"
COUNTRIES = ("DE", "ES", "FR", "IT", "NL", "PT")
YEARS = range(2015, 2025)
SERIES = {
    "resident_airline_co2_tonnes": ("env_ac_ainah_r2", {"airpol": "CO2", "nace_r2": "H51", "unit": "T"}),
    "nonresident_accommodation_arrivals": (
        "tour_occ_arnat", {"c_resid": "FOR", "unit": "NR", "nace_r2": "I551-I553"}
    ),
    "nonresident_accommodation_nights": (
        "tour_occ_ninat", {"c_resid": "FOR", "unit": "NR", "nace_r2": "I551-I553"}
    ),
}
OUTPUT = Path(__file__).with_name("jakeybakeypants-baseline-results-soc-20148.json")


def load_series(dataset, options):
    url = API + dataset + "?" + urlencode({
        "lang": "EN", "freq": "A", **options, "geo": COUNTRIES,
        "sinceTimePeriod": YEARS.start, "untilTimePeriod": YEARS.stop - 1,
    }, doseq=True)
    with urlopen(url, timeout=40) as response:
        data = json.load(response)
    domains = [
        sorted(data["dimension"][dimension]["category"]["index"],
               key=data["dimension"][dimension]["category"]["index"].get)
        for dimension in data["id"]
    ]
    if list(map(len, domains)) != data["size"]:
        raise ValueError(f"Inconsistent JSON-stat dimension sizes in {dataset}")
    geo_axis, year_axis = data["id"].index("geo"), data["id"].index("time")
    entries = {}
    for offset, keys in enumerate(itertools.product(*domains)):
        number = data["value"].get(str(offset))
        if number is None or not math.isfinite(number) or number <= 0:
            raise ValueError(f"Missing or invalid value in {dataset}: {keys}")
        key = (keys[geo_axis], int(keys[year_axis]))
        if key in entries:
            raise ValueError(f"Duplicate value in {dataset}: {key}")
        entries[key] = (number, data.get("status", {}).get(str(offset)))
    if set(entries) != set(itertools.product(COUNTRIES, YEARS)):
        raise ValueError(f"Unbalanced Eurostat grid: {dataset}")
    return url, entries


def annual_summary(rows):
    summary = {}
    for key, (emissions, arrivals, nights) in rows.items():
        summary[key] = (emissions, arrivals, nights, 1000 * emissions / arrivals, 1000 * emissions / nights)
    return summary


def changes(rows, earlier, later):
    keys = ("airline_co2", "accommodation_arrivals", "accommodation_nights",
            "mismatched_kg_per_arrival", "mismatched_kg_per_night")
    return {
        f"{key}_pct": round(100 * (b / a - 1), 6)
        for key, a, b in zip(keys, rows[earlier], rows[later])
    }


def main():
    sources = {}
    columns = {}
    for series, (dataset, options) in SERIES.items():
        sources[series], columns[series] = load_series(dataset, options)
    rows = []
    by_country = {}
    for country in COUNTRIES:
        numbers = {}
        for year in YEARS:
            selections = [column[country, year] for column in columns.values()]
            numbers[year] = tuple(value for value, status in selections)
            rows.append([country, year, *[list(item) for item in selections]])
        by_country[country] = annual_summary(numbers)
    pooled = annual_summary({
        year: tuple(sum(by_country[country][year][field] for country in COUNTRIES) for field in range(3))
        for year in YEARS
    })
    periods = ((2019, 2020), (2019, 2024), (2020, 2024))
    key_numbers = {
        f"{previous}_{current}": {
            "pooled": changes(pooled, previous, current),
            "countries": {
                country: changes(by_country[country], previous, current) for country in COUNTRIES
            },
        }
        for previous, current in periods
    }
    report = {
        "problem_id": "SOC-20148",
        "sources": sources,
        "data_columns": ["country", "year"] + [f"{series}: [value, status]" for series in SERIES],
        "normalized_rows_sha256": hashlib.sha256(
            json.dumps(rows, separators=(",", ":"), allow_nan=False).encode()
        ).hexdigest(),
        "observations": rows,
        "key_numbers": key_numbers,
    }
    OUTPUT.write_text(json.dumps(report, indent=2, allow_nan=False) + "\n", encoding="utf-8")
    print(OUTPUT)


if __name__ == "__main__":
    main()
