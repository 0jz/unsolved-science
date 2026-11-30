"""Test what cross-border-only evaluation misses in USITC trade data."""
import csv
import hashlib
import io
import json
import math
from itertools import combinations, product
from pathlib import Path
from statistics import mean
from urllib.request import urlopen
from zipfile import ZipFile

INDUSTRIES = {138: "Motor vehicles", 140: "Parts/accessories for automobiles"}
ROOT = "https://www.usitc.gov/data/gravity/itpd_e/r2025/"
REGIONS = {
    "North_America": ("CAN", "MEX", "USA"),
    "Europe": ("DEU", "FRA", "ITA"),
}
PERIODS = {"development": (2004, 2012), "later": (2018, 2022)}
SCALE = 0.1
OUTPUT = Path(__file__).with_name("jakeybakeypants-baseline-results-econ-10008.json")


def selected_flows(industry):
    filename = f"ITPD_E_R2025_{industry}.csv"
    url = ROOT + filename + ".zip"
    with urlopen(url, timeout=90) as response:
        archive = response.read()
    expected = {
        (a, b, year)
        for countries in REGIONS.values()
        for a, b in product(countries, repeat=2)
        for start, end in PERIODS.values()
        for year in range(start, end + 1)
    }
    selected = {}
    with ZipFile(io.BytesIO(archive)) as zipped, zipped.open(filename) as member:
        for row in csv.DictReader(io.TextIOWrapper(member, encoding="utf-8", newline="")):
            key = (row["exporter_iso3"], row["importer_iso3"], int(row["year"]))
            if key not in expected:
                continue
            if key in selected or int(row["industry_id"]) != industry:
                raise ValueError(f"Unexpected or duplicate flow in industry {industry}: {key}")
            value = float(row["trade"])
            if not math.isfinite(value) or value < 0:
                raise ValueError(f"Invalid trade value for industry {industry}: {key}")
            selected[key] = (value, row["flag_mirror"], row["flag_zero"])
    return url, hashlib.sha256(archive).hexdigest(), selected


def home_trade_wedge(domestic_a, domestic_b, exports_ab, exports_ba):
    return (math.log(domestic_a) + math.log(domestic_b)
            - math.log(exports_ab) - math.log(exports_ba)) / 2


def evaluate(flows, countries, start, end):
    missing_domestic = []
    missing_cross_border = []
    usable = []
    for year in range(start, end + 1):
        for a, b in product(countries, repeat=2):
            key = (a, b, year)
            if key not in flows or flows[key][0] <= 0:
                destination = missing_domestic if a == b else missing_cross_border
                destination.append([a, b, year, "absent" if key not in flows else "zero"])
        for a, b in combinations(countries, 2):
            keys = [(a, a, year), (b, b, year), (a, b, year), (b, a, year)]
            if any(key not in flows or flows[key][0] <= 0 for key in keys):
                continue
            aa, bb, ab, ba = (flows[key][0] for key in keys)
            usable.append({
                "pair": [a, b],
                "year": year,
                "observed_log_wedge": home_trade_wedge(aa, bb, ab, ba),
                "rescaled_domestic_log_wedge": home_trade_wedge(SCALE * aa, SCALE * bb, ab, ba),
            })
    wedges = [row["observed_log_wedge"] for row in usable]
    corrupted = [row["rescaled_domestic_log_wedge"] for row in usable]
    key_numbers = {
        "expected_pair_years": math.comb(len(countries), 2) * (end - start + 1),
        "complete_positive_quartets": len(usable),
        "domestic_missing_or_zero_flows": len(missing_domestic),
        "cross_border_missing_or_zero_flows": len(missing_cross_border),
        "observed_mean_log_wedge": round(mean(wedges), 6) if usable else None,
        "rescaled_mean_log_wedge": round(mean(corrupted), 6) if usable else None,
        "rescaled_wedge_mae_log_units": round(mean(abs(o - c) for o, c in zip(wedges, corrupted)), 6) if usable else None,
        "rescaled_cross_border_mae_log_units": 0 if usable else None,
        "rescaled_sign_reversals": sum(o * c < 0 for o, c in zip(wedges, corrupted)),
    }
    return key_numbers, {
        "missing_or_zero_domestic_keys": missing_domestic,
        "missing_or_zero_cross_border_keys": missing_cross_border,
        "scored_rows": usable,
    }


def main():
    sources = {}
    audit_cells = {}
    key_numbers = {}
    for industry, name in INDUSTRIES.items():
        url, sha256, selected = selected_flows(industry)
        sources[industry] = {"industry": name, "url": url, "archive_sha256": sha256}
        for region, countries in REGIONS.items():
            for period, (start, end) in PERIODS.items():
                key = f"{industry}_{region}_{period}"
                numbers, details = evaluate(selected, countries, start, end)
                key_numbers[key] = numbers
                audit_cells[key] = details
    report = {
        "problem_id": "ECON-10008",
        "sources": sources,
        "regions": REGIONS,
        "periods_inclusive": PERIODS,
        "units": "USITC millions of current US dollars before the log transform",
        "domestic_control_multiplier": SCALE,
        "control": "Diagnostic oracle retains the observed cross-border cells and rescales only domestic flows.",
        "key_numbers": key_numbers,
        "audit_cells": audit_cells,
    }
    OUTPUT.write_text(json.dumps(report, indent=2, allow_nan=False) + "\n", encoding="utf-8")
    print(OUTPUT)


if __name__ == "__main__":
    main()
