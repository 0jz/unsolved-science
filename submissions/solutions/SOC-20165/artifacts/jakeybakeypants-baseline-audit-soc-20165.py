"""Compare published CBSA household Gini with an average of county Ginis."""
import argparse
from collections import defaultdict
import hashlib
import io
import json
from math import ceil, fsum
from pathlib import Path
import re
from statistics import fmean
from urllib.request import Request, urlopen

CENSUS = "https://www2.census.gov/programs-surveys/acs/summary_file"
DIRECTORIES = {2019: "prototype/5YRData", 2024: "table-based-SF/data/5YRData"}
GINI = "B19083"
HOUSEHOLDS = "B11001"
THRESHOLD = 0.005
RESULT = Path(__file__).with_name("jakeybakeypants-baseline-results-soc-20165.json")
KEY = re.compile(r"^(050|310|313)(....)US([0-9]+)$")


def fetch(year, table, source_directory):
    filename = f"acsdt5y{year}-{table.lower()}.dat"
    url = f"{CENSUS}/{year}/{DIRECTORIES[year]}/{filename}"
    if source_directory is not None:
        return (source_directory / filename).read_bytes(), url
    request = Request(url, headers={"User-Agent": "UnsolvedScience/1.0 (public benchmark audit)"})
    with urlopen(request, timeout=120) as response:
        raw = response.read()
    return raw, url


def sample(raw, table):
    value_name = f"{table}_E001"
    margin_name = f"{table}_M001"
    values = {}
    components = defaultdict(set)
    column = {"050": 5, "310": 5, "313": 10}
    reader = io.StringIO(raw.decode("utf-8-sig"))
    heading = reader.readline().rstrip("\r\n").split("|")[:3]
    if heading != ["GEO_ID", value_name, margin_name]:
        raise ValueError(f"Unrecognized Census summary table fields for {table}: {heading}")
    for line in reader:
        geoid, _, remainder = line.partition("|")
        match = KEY.fullmatch(geoid)
        if match is None:
            continue
        level, variant, code = match.groups()
        if len(code) != column[level]:
            raise ValueError(f"Unrecognized geography code: {geoid}")
        if variant[-2:] != "00":
            continue
        if level == "313":
            components[code[:5]].add(code[5:])
            continue
        key = (level, code)
        if key in values:
            raise ValueError(f"Duplicate Census geography row: {key}")
        try:
            value = float(remainder.partition("|")[0])
        except ValueError:
            continue
        if table == GINI and (not 0 <= value <= 1):
            continue
        if table == HOUSEHOLDS and value <= 0:
            continue
        values[key] = value
    if not components:
        raise ValueError("No CBSA-to-county geography rows found in summary level 313")
    return values, components


def geographies(gini, counts, components):
    stable = {}
    for cbsa, counties in components.items():
        if len(counties) < 2 or any(fips.startswith("72") for fips in counties):
            continue
        key = ("310", cbsa)
        if key not in gini or key not in counts:
            continue
        if not all(("050", fips) in gini and ("050", fips) in counts for fips in counties):
            continue
        counties = sorted(counties)
        county_count = sum(counts["050", fips] for fips in counties)
        if county_count != counts[key]:
            continue
        proxy = fsum(gini["050", fips] * counts["050", fips] for fips in counties) / county_count
        stable[cbsa] = (tuple(counties), gini[key], proxy)
    if not stable:
        raise ValueError("No multicounty CBSAs with reconciled published household totals")
    return stable


def summarize(codes, panels):
    per_year = {}
    for year, panel in panels.items():
        errors = [panel[code][1] - panel[code][2] for code in codes]
        biggest = max(codes, key=lambda code: abs(panel[code][1] - panel[code][2]))
        row = panel[biggest]
        top_count = ceil(len(codes) / 4)
        true_top = set(sorted(codes, key=lambda code: (-panel[code][1], code))[:top_count])
        proxy_top = set(sorted(codes, key=lambda code: (-panel[code][2], code))[:top_count])
        per_year[year] = {
            "n_cbsa": len(codes),
            "mae": round(fmean(map(abs, errors)), 8),
            "bias_true_minus_proxy": round(fmean(errors), 8),
            "n_absolute_error_gt_0_005": sum(round(abs(error), 10) > THRESHOLD for error in errors),
            "highest_inequality_quartile_size": top_count,
            "highest_inequality_quartile_missed_by_proxy": len(true_top - proxy_top),
            "worst_cbsa": biggest,
            "worst_true_gini": row[1],
            "worst_weighted_county_gini": round(row[2], 8),
        }

    first, last = tuple(panels)
    movements = [(panels[last][c][1] - panels[first][c][1],
                  panels[last][c][2] - panels[first][c][2]) for c in codes]
    material = [(target, proxy) for target, proxy in movements if round(abs(target), 10) > THRESHOLD]
    return {
        "per_vintage": per_year,
        "nonoverlapping_window_change": {
            "n_material_direct_changes_gt_0_005": len(material),
            "n_material_direction_errors": sum(target * proxy <= 0 for target, proxy in material),
            "mean_absolute_change_error": round(fmean(abs(target - proxy)
                                                     for target, proxy in movements), 8),
        },
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-directory", type=Path, help="Read four pinned Census files locally")
    parser.add_argument("--output", type=Path, default=RESULT)
    args = parser.parse_args()
    panels = {}
    sources = []
    for year in DIRECTORIES:
        by_table = {}
        for table in (GINI, HOUSEHOLDS):
            raw, url = fetch(year, table, args.source_directory)
            sources.append({"year": year, "table": table, "url": url,
                            "sha256": hashlib.sha256(raw).hexdigest()})
            by_table[table] = sample(raw, table)
        gini, _ = by_table[GINI]
        counts, membership = by_table[HOUSEHOLDS]
        panels[year] = geographies(gini, counts, membership)
    first, last = tuple(panels)
    codes = sorted(code for code in panels[first].keys() & panels[last].keys()
                   if panels[first][code][0] == panels[last][code][0])
    if len(codes) < 50:
        raise ValueError(f"Expected at least 50 fully reconciled, stable CBSAs, found {len(codes)}")
    geographic_holdout = [
        code for code in codes if int(hashlib.sha256(code.encode()).hexdigest(), 16) % 5 < 2
    ]
    if len(geographic_holdout) < 25:
        raise ValueError(f"Geographic holdout is too small: {len(geographic_holdout)}")
    holdout_set = set(geographic_holdout)
    development_geographies = [code for code in codes if code not in holdout_set]
    key_numbers = {
        "all_stable_cbsa": summarize(codes, panels),
        "development_geographies": summarize(development_geographies, panels),
        "geographic_holdout": summarize(geographic_holdout, panels),
    }
    report = {
        "problem_id": "SOC-20165",
        "sources": sources,
        "scope": "Stable multi-county United States core based statistical areas in both ACS five-year windows. Excludes Puerto Rico and requires an exact match between published CBSA and summed constituent county household counts.",
        "key_numbers": key_numbers,
    }
    args.output.write_text(json.dumps(report, indent=2, allow_nan=False) + "\n", encoding="utf-8")
    print(args.output)


if __name__ == "__main__":
    main()
