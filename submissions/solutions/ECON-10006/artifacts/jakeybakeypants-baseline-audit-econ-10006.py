"""Contrast total and ex-dividend returns for the same US stock portfolios."""
import csv
import hashlib
import io
import json
import math
from pathlib import Path
from statistics import mean
from urllib.request import urlopen
from zipfile import ZipFile

ROOT = "https://mba.tuck.dartmouth.edu/pages/faculty/ken.french/ftp/"
FILES = {
    "total": "Portfolios_Formed_on_D-P",
    "excluding_dividends": "Portfolios_Formed_on_D-P_Wout_Div",
}
PERIODS = {"development": (1963, 1989), "validation": (1990, 2004), "holdout": (2005, 2025)}
WEIGHTS = {"Value Weight": "value_weight", "Equal Weight": "equal_weight"}
OUTPUT = Path(__file__).with_name("jakeybakeypants-baseline-results-econ-10006.json")


def read_archive(stem):
    url = ROOT + stem + "_CSV.zip"
    with urlopen(url, timeout=45) as response:
        archive = response.read()
    with ZipFile(io.BytesIO(archive)) as zipped:
        entries = zipped.namelist()
        if len(entries) != 1 or not entries[0].lower().endswith(".csv"):
            raise ValueError(f"Expected one CSV from {url}")
        lines = zipped.read(entries[0]).decode("ascii").splitlines()
    returns = {}
    for section, weight in WEIGHTS.items():
        heading = section + " Returns -- Annual from January to December"
        line_index, = (i for i, line in enumerate(lines) if line.strip() == heading)
        table = csv.reader(lines[line_index + 1:])
        header = [field.strip() for field in next(table)]
        zero_index, high_index = header.index("<= 0"), header.index("Hi 30")
        for row in table:
            if not row:
                break
            year_token = row[0].strip()
            if len(year_token) != 4 or not year_token.isdecimal():
                raise ValueError(f"Unexpected annual table row in {stem}: {row}")
            year = int(year_token)
            if not 1963 <= year <= 2025:
                continue
            keyed = (weight, year)
            values = [float(row[zero_index]), float(row[high_index])]
            if keyed in returns or any(not math.isfinite(v) or v in {-99.99, -999} for v in values):
                raise ValueError(f"Missing or duplicate annual returns: {stem}, {keyed}")
            returns[keyed] = values
    return url, hashlib.sha256(archive).hexdigest(), returns


def summarize(rows):
    total = [row[2] - row[1] for row in rows]
    price = [row[4] - row[3] for row in rows]
    return {
        "calendar_years": len(rows),
        "mean_high_minus_zero_total_return_pp": round(mean(total), 6),
        "mean_high_minus_zero_ex_dividend_return_pp": round(mean(price), 6),
        "mean_total_minus_ex_dividend_spread_pp": round(mean(t - p for t, p in zip(total, price)), 6),
        "years_total_positive_but_ex_dividend_negative": [
            row[0] for row, t, p in zip(rows, total, price) if t > 0 > p
        ],
        "years_total_and_ex_dividend_spread_opposite_signs": sum(
            t * p < 0 for t, p in zip(total, price)
        ),
    }


def main():
    sources, series = {}, {}
    for component, stem in FILES.items():
        url, digest, series[component] = read_archive(stem)
        sources[component] = {"url": url, "archive_sha256": digest}
    rows_by_weight = {
        weight: [
            [year, *series["total"][weight, year], *series["excluding_dividends"][weight, year]]
            for year in range(1963, 2026)
        ]
        for weight in WEIGHTS.values()
    }
    key_numbers = {
        weight: {
            period: summarize([row for row in rows if start <= row[0] <= end])
            for period, (start, end) in PERIODS.items()
        }
        for weight, rows in rows_by_weight.items()
    }
    report = {
        "problem_id": "ECON-10006",
        "sources": sources,
        "periods_inclusive": PERIODS,
        "columns": ["year", "zero_Dp_total_pct", "high_Dp_total_pct",
                    "zero_Dp_ex_dividend_pct", "high_Dp_ex_dividend_pct"],
        "rows_by_weight": rows_by_weight,
        "key_numbers": key_numbers,
    }
    OUTPUT.write_text(json.dumps(report, indent=2, allow_nan=False) + "\n", encoding="utf-8")
    print(OUTPUT)


if __name__ == "__main__":
    main()
