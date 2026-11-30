"""Check whether equal published four-firm shares determine concentration."""
import csv
import hashlib
import io
import json
from collections import defaultdict
from decimal import Decimal
from pathlib import Path
from statistics import mean
from urllib.request import urlopen
from zipfile import ZipFile

OUTPUT = Path(__file__).with_name("jakeybakeypants-baseline-results-soc-20571.json")
DEVELOPMENT = ("21", "22", "23", "31", "32", "33")
HELD_SECTORS = ("42", "44", "45", "51", "54")


def read_table(year):
    name = f"EC{year % 100:02d}00SIZECONCEN"
    url = f"https://www2.census.gov/programs-surveys/economic-census/data/{year}/sector00/{name}.zip"
    with urlopen(url, timeout=40) as response:
        archive = response.read()
    industry_rows = defaultdict(dict)
    with ZipFile(io.BytesIO(archive)) as zipped, zipped.open(name + ".dat") as data:
        for row in csv.DictReader(io.TextIOWrapper(data, encoding="utf-8-sig", newline=""), delimiter="|"):
            code, rank = row[f"NAICS{year}"], row["CONCENFI"]
            if row["#GEOTYPE"] != "01" or row["TYPOP"] != "00":
                continue
            if len(code) != 6 or not code.isdecimal() or rank not in {"604", "650"}:
                continue
            if rank in industry_rows[code]:
                raise ValueError(f"Duplicate industry/rank key: {year}, {code}, {rank}")
            industry_rows[code][rank] = row
    matched = {
        code: (Decimal(rows["604"]["VAL_PCT"]), Decimal(rows["650"]["HHI"]))
        for code, rows in industry_rows.items()
        if set(rows) == {"604", "650"} and not rows["604"]["VAL_PCT_F"] and not rows["650"]["HHI_F"]
    }
    return {"url": url, "sha256": hashlib.sha256(archive).hexdigest(),
            "industry_keys_before_pair_and_release_status_checks": len(industry_rows)}, matched


def fit_scale(panel):
    terms = [(float(cr4)**2, float(hhi)) for cr4, hhi in panel.values()]
    return sum(x*y for x, y in terms) / sum(x*x for x, _ in terms)


def summarize(panel, scale):
    groups = defaultdict(list)
    for code, (cr4, hhi) in panel.items():
        groups[cr4].append((hhi, code))
    collisions = [
        (max(rows)[0] - min(rows)[0], cr4, min(rows), max(rows))
        for cr4, rows in groups.items() if len(rows) > 1
    ]
    spread, cr4, low, high = max(collisions)
    return {
        "eligible_industries": len(panel),
        "reported_CR4_tie_groups": len(collisions),
        "reported_CR4_tie_groups_with_distinct_HHI": sum(item[0] > 0 for item in collisions),
        "max_HHI_gap_at_equal_reported_CR4": float(spread),
        "example_reported_CR4_pct": float(cr4),
        "low_HHI": {"industry_code": low[1], "reported_value": float(low[0])},
        "high_HHI": {"industry_code": high[1], "reported_value": float(high[0])},
        "minimum_worst_error_for_single_prediction_at_example_CR4": float(spread / 2),
        "frozen_CR4_squared_baseline_MAE_HHI_points": round(
            mean(abs(scale * float(c)**2 - float(h)) for c, h in panel.values()), 6
        ),
    }


def main():
    source_2017, panel_2017 = read_table(2017)
    source_2022, panel_2022 = read_table(2022)
    shards = {
        "development_2017": {k: v for k, v in panel_2017.items() if k[:2] in DEVELOPMENT},
        "temporal_2022": {k: v for k, v in panel_2022.items() if k[:2] in DEVELOPMENT},
        "sector_and_time_2022": {k: v for k, v in panel_2022.items() if k[:2] in HELD_SECTORS},
        "all_2017": panel_2017,
        "all_2022": panel_2022,
    }
    scale = fit_scale(shards["development_2017"])
    report = {
        "problem_id": "SOC-20571",
        "sources": {"2017": source_2017, "2022": source_2022},
        "development_prefixes": DEVELOPMENT,
        "held_sector_prefixes": HELD_SECTORS,
        "coefficient_fitted_only_in_2017_development": scale,
        "key_numbers": {name: summarize(rows, scale) for name, rows in shards.items()},
    }
    OUTPUT.write_text(json.dumps(report, indent=2, allow_nan=False) + "\n", encoding="utf-8")
    print(OUTPUT)


if __name__ == "__main__":
    main()
