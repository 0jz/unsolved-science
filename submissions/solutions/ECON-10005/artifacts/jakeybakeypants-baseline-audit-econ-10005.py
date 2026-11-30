"""Compare a mean-only equity premium baseline with public US return data."""
import csv
import hashlib
import io
import json
import math
from pathlib import Path
from statistics import mean, stdev
from urllib.request import urlopen
from zipfile import ZipFile

FACTORS = (
    "https://mba.tuck.dartmouth.edu/pages/faculty/ken.french/ftp/"
    "F-F_Research_Data_Factors_CSV.zip"
)
CPI = (
    "https://fred.stlouisfed.org/graph/fredgraph.csv"
    "?id=CPIAUCNS&cosd=1969-12-01&coed=2023-12-01"
)
OUTPUT = Path(__file__).with_name("jakeybakeypants-baseline-results-econ-10005.json")
WINDOWS = {"development": (1970, 1999), "holdout": (2000, 2023)}


def fetch(url):
    with urlopen(url, timeout=45) as response:
        return response.read()


def public_observations():
    with ZipFile(io.BytesIO(fetch(FACTORS))) as archive:
        text = archive.read("F-F_Research_Data_Factors.csv").decode("ascii")
    cpi = {}
    for row in csv.DictReader(fetch(CPI).decode("ascii").splitlines()):
        date = row["observation_date"]
        if date.endswith("-12-01"):
            cpi[int(date[:4])] = float(row["CPIAUCNS"])

    annual = {}
    for row in csv.reader(text.splitlines()):
        if len(row) != 5 or len(row[0].strip()) != 4 or not row[0].strip().isdigit():
            continue
        year = int(row[0])
        if 1970 <= year <= 2023:
            if year in annual:
                raise ValueError(f"Duplicate annual return row: {year}")
            annual[year] = [float(row[1]), float(row[4])]
    return [[year, *annual[year], cpi[year - 1], cpi[year]] for year in range(1970, 2024)]


def real_returns(rows):
    output = []
    for year, spread_pct, bill_pct, prior_cpi, current_cpi in rows:
        if not all(math.isfinite(x) and x > 0 for x in (prior_cpi, current_cpi)):
            raise ValueError(f"Invalid CPI at {year}")
        inflation_factor = current_cpi / prior_cpi
        real_bill = 100 * ((1 + bill_pct / 100) / inflation_factor - 1)
        real_spread = spread_pct / inflation_factor
        if not math.isfinite(real_spread) or not math.isfinite(real_bill):
            raise ValueError(f"Invalid return at {year}")
        output.append((year, real_spread, real_bill))
    return output


def summarize(returns, bounds):
    start, end = bounds
    pairs = [(spread, bill) for year, spread, bill in returns if start <= year <= end]
    spreads, bills = zip(*pairs)
    market = [spread + bill for spread, bill in pairs]
    return {
        "years": len(pairs),
        "mean_real_market_minus_bill_pp": mean(spreads),
        "sd_real_market_return_pp": stdev(market),
        "mean_real_bill_return_pp": mean(bills),
        "sd_real_market_minus_bill_pp": stdev(spreads),
    }


def main():
    rows = public_observations()
    returns = real_returns(rows)
    metrics = {name: summarize(returns, bounds) for name, bounds in WINDOWS.items()}
    dev = metrics["development"]
    holdout = metrics["holdout"]
    constant_premium = dev["mean_real_market_minus_bill_pp"]
    constant_bill = dev["mean_real_bill_return_pp"]
    key_numbers = {
        "development_real_premium_pp": round(constant_premium, 6),
        "holdout_real_premium_pp": round(holdout["mean_real_market_minus_bill_pp"], 6),
        "holdout_real_market_volatility_pp": round(holdout["sd_real_market_return_pp"], 6),
        "holdout_real_bill_mean_pp": round(holdout["mean_real_bill_return_pp"], 6),
        "constant_baseline_holdout_premium_error_pp": round(
            abs(constant_premium - holdout["mean_real_market_minus_bill_pp"]), 6
        ),
        "constant_baseline_holdout_volatility_pp": 0,
        "constant_baseline_holdout_bill_mean_error_pp": round(
            abs(constant_bill - holdout["mean_real_bill_return_pp"]), 6
        ),
    }
    report = {
        "problem_id": "ECON-10005",
        "sources": [FACTORS, CPI],
        "windows_inclusive": WINDOWS,
        "input_columns": ["year", "market_minus_bill_pct", "bill_pct", "prior_dec_cpi", "dec_cpi"],
        "input_observations": rows,
        "normalized_input_sha256": hashlib.sha256(
            json.dumps(rows, separators=(",", ":"), allow_nan=False).encode()
        ).hexdigest(),
        "observed_moments": metrics,
        "mean_only_baseline": {
            "fit": "Repeat both development means every year, with market = bill + spread.",
            "holdout_mean_real_market_minus_bill_pp": constant_premium,
            "holdout_mean_real_bill_return_pp": constant_bill,
            "holdout_sd_real_market_return_pp": 0,
        },
        "key_numbers": key_numbers,
    }
    OUTPUT.write_text(json.dumps(report, indent=2, allow_nan=False) + "\n", encoding="utf-8")
    print(OUTPUT)


if __name__ == "__main__":
    main()
