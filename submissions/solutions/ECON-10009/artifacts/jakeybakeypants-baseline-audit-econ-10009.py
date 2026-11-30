#!/usr/bin/env python3
"""Measure the sensitivity of U.S. equity home bias to geographic attribution."""

import argparse
import csv
import hashlib
import io
import json
import statistics
import zipfile
from decimal import Decimal
from html.parser import HTMLParser
from pathlib import Path
from urllib.request import Request, urlopen


FED_URL = (
    "https://www.federalreserve.gov/econres/notes/feds-notes/"
    "globalization-and-the-reach-of-multinationals-implications-for-portfolio-accessible-20201218.htm"
)
TIC_URL = "https://ticdata.treasury.gov/resource-center/data-chart-center/tic/Documents/feds_note_nationalitydata_to2025.zip"
RESULTS_PATH = Path(__file__).with_name("jakeybakeypants-baseline-results-econ-10009.json")
BASES = ("residence", "nationality", "revenue")
HOLDINGS_FIGURES = {"1a": "residence", "1b": "nationality", "1c": "revenue"}
REGIONS = ("AFE", "EME", "Fin. centers", "U.S.")
BIAS_COLUMNS = {
    "Nationality-based definition": "nationality",
    "Residence-based definition": "residence",
    "Revenue exposure-based definition": "revenue",
}
TIC_DESTINATIONS = {
    "1007": "UNITED STATES",
    "13005": "UNITED KINGDOM",
    "29998": "CANADA",
    "35602": "BERMUDA",
    "36137": "CAYMAN ISLANDS",
    "41408": "CHINA, MAINLAND",
    "42609": "JAPAN",
}


class FedTables(HTMLParser):
    """Collect rows only from the four identified accessible figure tables."""

    def __init__(self):
        super().__init__()
        self.tables = {}
        self.figure = None
        self.row = None
        self.cell = None

    def handle_starttag(self, tag, attrs):
        if tag == "table":
            title = dict(attrs).get("title", "").replace(":", " ").replace(".", " ")
            parts = title.split()
            if len(parts) >= 2 and parts[0] == "Figure" and parts[1] in (*HOLDINGS_FIGURES, "4"):
                self.figure = parts[1]
                if self.figure in self.tables:
                    raise ValueError(f"Duplicate Fed table: {self.figure}")
                self.tables[self.figure] = []
        if self.figure is not None and tag == "tr":
            self.row = []
        if self.row is not None and tag in {"td", "th"}:
            self.cell = []

    def handle_data(self, data):
        if self.cell is not None:
            self.cell.append(data)

    def handle_endtag(self, tag):
        if self.cell is not None and tag in {"td", "th"}:
            self.row.append("".join(self.cell).strip())
            self.cell = None
        if self.row is not None and tag == "tr":
            self.tables[self.figure].append(self.row)
            self.row = None
        if tag == "table":
            self.figure = None


def source_bytes(url, local_path):
    if local_path is not None:
        return local_path.read_bytes()
    request = Request(url, headers={
        "User-Agent": "UnsolvedScience/1.0 (public research replication)",
        "Accept": "text/html, */*" if url == FED_URL else "application/zip, */*",
    })
    with urlopen(request, timeout=30) as response:
        return response.read()


def annual_table(rows, expected_columns):
    columns, *observations = rows
    if columns[0] != "Year" or set(columns[1:]) != set(expected_columns):
        raise ValueError(f"Unexpected Fed columns: {columns}")
    data = {}
    for year, *values in observations:
        year = int(year)
        if year in data:
            raise ValueError(f"Duplicate Fed row for {year}")
        data[year] = dict(zip(columns[1:], map(Decimal, values), strict=True))
    if set(data) != set(range(2003, 2019)):
        raise ValueError("Fed tables must contain each annual observation from 2003 to 2018.")
    return data


def parse_fed(raw):
    parser = FedTables()
    parser.feed(raw.decode("utf-8"))
    parser.close()
    holdings = {
        basis: annual_table(parser.tables[figure], REGIONS)
        for figure, basis in HOLDINGS_FIGURES.items()
    }
    bias = annual_table(parser.tables["4"], BIAS_COLUMNS)
    output = {}
    for year, published_bias in bias.items():
        foreign_shares = {}
        totals = {}
        for basis, table in holdings.items():
            domestic_value = table[year]["U.S."]
            portfolio_value = sum(table[year].values())
            non_us_value = portfolio_value - domestic_value
            foreign_shares[basis] = float(round(100 * non_us_value / portfolio_value, 6))
            totals[basis] = portfolio_value
        if max(totals.values()) - min(totals.values()) > Decimal("0.02"):
            raise ValueError(f"Portfolio attribution failed the published rounding tolerance for {year}")
        output[str(year)] = {
            "published_home_bias": {BIAS_COLUMNS[key]: float(value) for key, value in published_bias.items()},
            "foreign_share_pct": foreign_shares,
            "portfolio_total_usd_billions": {basis: float(value) for basis, value in totals.items()},
            "residence_minus_revenue_bias": float(
                published_bias["Residence-based definition"] - published_bias["Revenue exposure-based definition"]
            ),
        }
    return output


def parse_tic(raw):
    with zipfile.ZipFile(io.BytesIO(raw)) as archive:
        contents = archive.read("common_stock_data_table.csv").decode("utf-8-sig")
    records = csv.DictReader(io.StringIO(contents))
    names = {**TIC_DESTINATIONS, "99996": "GRAND TOTAL"}
    rows = {}
    for record in records:
        code = record["cntry_code"]
        if code in names:
            if code in rows or record["cntry_name"] != names[code]:
                raise ValueError(f"Duplicate or unexpected TIC label for code {code}")
            rows[code] = record
    if set(rows) != set(names):
        raise ValueError("Missing one or more prespecified TIC rows.")

    output = {}
    for year in range(2003, 2026):
        residence, nationality = (f"market_value_{basis}_{year}" for basis in ("residence", "nationality"))
        total = int(rows["99996"][residence])
        us_parent = int(rows["1007"][nationality])
        if total <= 0 or total != int(rows["99996"][nationality]) or int(rows["1007"][residence]) != 0:
            raise ValueError(f"TIC grand totals or U.S. residence observation are inconsistent in {year}.")
        destinations = {}
        for code in TIC_DESTINATIONS:
            resident_value, national_value = int(rows[code][residence]), int(rows[code][nationality])
            if not (0 <= resident_value <= total and 0 <= national_value <= total):
                raise ValueError(f"Invalid selected destination value for {code} in {year}.")
            destinations[code] = {
                "residence_usd_millions": resident_value,
                "nationality_usd_millions": national_value,
                "nationality_minus_residence_share_pp": round(100 * (national_value - resident_value) / total, 6),
            }
        output[str(year)] = {
            "same_residence_defined_universe_usd_millions": total,
            "us_parent_usd_millions": us_parent,
            "us_parent_pct_of_residence_foreign_common_stock": round(100 * us_parent / total, 6),
            "non_us_parent_or_residual_usd_millions": total - us_parent,
            "destinations": destinations,
        }
    return output


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--fed-html", type=Path, help="Use an archived copy of the Federal Reserve accessible page.")
    args.add_argument("--tic-zip", type=Path, help="Use an archived copy of the Treasury ZIP release.")
    args = args.parse_args()

    fed_raw = source_bytes(FED_URL, args.fed_html)
    tic_raw = source_bytes(TIC_URL, args.tic_zip)
    fed = parse_fed(fed_raw)
    tic = parse_tic(tic_raw)
    normalized_fed = json.dumps(fed, sort_keys=True, separators=(",", ":")).encode("utf-8")
    test_destinations = ("1007", "35602", "36137", "41408")
    report = {
        "problem_id": "ECON-10009",
        "sources": {
            "fed": {
                "url": FED_URL,
                "normalized_figure_results_sha256": hashlib.sha256(normalized_fed).hexdigest(),
                "figures": ["1a", "1b", "1c", "4"],
            },
            "tic": {"url": TIC_URL, "sha256": hashlib.sha256(tic_raw).hexdigest(), "file": "common_stock_data_table.csv"},
        },
        "fed_year_end": fed,
        "tic_year_end": tic,
        "tic_destination_codes": TIC_DESTINATIONS,
        "summary": {
            "fed_years": len(fed),
            "years_residence_bias_at_least_0_50_and_revenue_bias_below_0_50": sum(
                row["published_home_bias"]["residence"] >= 0.50 > row["published_home_bias"]["revenue"]
                for row in fed.values()
            ),
            "mean_fed_residence_minus_revenue_bias": round(
                statistics.fmean(row["residence_minus_revenue_bias"] for row in fed.values()), 6
            ),
            "fed_2015_2018_frozen_2014_mae": {
                basis: round(statistics.fmean(
                    abs(fed[str(year)]["published_home_bias"][basis] - fed["2014"]["published_home_bias"][basis])
                    for year in range(2015, 2019)
                ), 6)
                for basis in BASES
            },
            "tic_2019_2025_test_destination_identity_mapping_mae_pp": round(statistics.fmean(
                abs(tic[str(year)]["destinations"][code]["nationality_minus_residence_share_pp"])
                for year in range(2019, 2026)
                for code in test_destinations
            ), 6),
            "tic_2019_2025_test_destination_codes": test_destinations,
        },
    }
    output = json.dumps(report, indent=2, allow_nan=False) + "\n"
    RESULTS_PATH.write_text(output, encoding="utf-8")
    print(output, end="")


if __name__ == "__main__":
    main()
