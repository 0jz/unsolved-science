#!/usr/bin/env python3
"""Compare reported Italian trade payables with a municipality's arrears disclosures."""

import argparse
import hashlib
import itertools
import json
import re
from decimal import Decimal
from html.parser import HTMLParser
from pathlib import Path
from urllib.request import Request, urlopen


EDP_URL = (
    "https://ec.europa.eu/eurostat/api/dissemination/statistics/1.0/data/gov_10dd_edpt1"
    "?lang=en&freq=A&unit=MIO_EUR&unit=PC_GDP&sector=S13&na_item=AF_81L&geo=IT"
    "&sinceTimePeriod=2019&untilTimePeriod=2025"
)
COMO_URL = (
    "https://comune.como.it/amministrazione-trasparente/pagamenti-dellamministrazione/"
    "indicatore-di-tempestivita-dei-pagamenti/"
)
RESULTS = Path(__file__).with_name("jakeybakeypants-baseline-results-soc-20504.json")
YEARS = range(2019, 2026)
YEAR_END = re.compile(r"\b31/12/(20\d{2})\s*:\s*euro\s*([\d.]+,\d{2})\s*$", re.IGNORECASE)
ARREARS_LABEL = re.compile(r"scaduti\s+e\s+non\s+pagati", re.IGNORECASE)
METRICS = {
    "creditor_firms": re.compile(r"^Numero delle imprese creditrici\s*:\s*(\d+)\s*$", re.IGNORECASE),
    "weighted_payment_time_days": re.compile(
        r"^Tempo medio ponderato di pagamento\s*:\s*([+-]?\s*\d+(?:,\d+)?)(?:\s*(?:giorni|gg))?\s*$",
        re.IGNORECASE,
    ),
    "weighted_paid_invoice_delay_days": re.compile(
        r"^Tempo medio ponderato di ritardo\s*:\s*([+-]?\s*\d+(?:,\d+)?)(?:\s*(?:giorni|gg))?\s*$",
        re.IGNORECASE,
    ),
}


def data_bytes(url, archived):
    if archived is not None:
        return archived.read_bytes()
    request = Request(url, headers={"User-Agent": "UnsolvedScience-SOC-20504/1.0"})
    with urlopen(request, timeout=30) as response:
        return response.read()


def italian_decimal(value):
    return Decimal(value.replace(".", "").replace(",", ".").replace(" ", ""))


class MunicipalLists(HTMLParser):
    """Collect list items together so neighboring quarters cannot supply a metric."""

    def __init__(self):
        super().__init__()
        self.stack = []
        self.item = None
        self.completed_lists = []

    def handle_starttag(self, tag, attrs):
        if tag == "ul":
            self.stack.append([])
        elif tag == "li" and self.stack:
            self.item = []

    def handle_data(self, data):
        if self.item is not None:
            self.item.append(data)

    def handle_endtag(self, tag):
        if tag == "li" and self.item is not None:
            self.stack[-1].append(" ".join("".join(self.item).split()))
            self.item = None
        elif tag == "ul" and self.stack:
            self.completed_lists.append(self.stack.pop())


def extract_como(raw):
    parser = MunicipalLists()
    parser.feed(raw.decode("utf-8"))
    parser.close()
    by_year = {}
    for lines in parser.completed_lists:
        dates = [match for line in lines if ARREARS_LABEL.search(line) and (match := YEAR_END.search(line))]
        if not dates:
            continue
        year = int(dates[0][1])
        if year not in YEARS:
            continue
        if len(dates) != 1 or year in by_year:
            raise ValueError(f"Ambiguous year-end arrears disclosure for {year}.")
        metrics = {"overdue_unpaid_at_dec31_eur": italian_decimal(dates[0][2])}
        for field, pattern in METRICS.items():
            values = [match[1] for line in lines if (match := pattern.fullmatch(line))]
            if len(values) != 1:
                raise ValueError(f"Expected one published {field} for {year}.")
            metrics[field] = int(values[0]) if field == "creditor_firms" else italian_decimal(values[0])
        by_year[year] = metrics
    if set(by_year) != set(YEARS):
        raise ValueError("Missing target Como year-end disclosures.")
    return dict(sorted(by_year.items()))


def extract_edp(raw):
    table = json.loads(raw, parse_float=Decimal)
    dims, sizes = table["id"], table["size"]
    expected_dims = {"freq", "unit", "sector", "na_item", "geo", "time"}
    if set(dims) != expected_dims:
        raise ValueError(f"Unexpected Eurostat dimensions: {dims}")
    expected = {
        "freq": {"A"}, "unit": {"MIO_EUR", "PC_GDP"}, "sector": {"S13"},
        "na_item": {"AF_81L"}, "geo": {"IT"}, "time": set(map(str, YEARS)),
    }
    axes = []
    for dim, size in zip(dims, sizes, strict=True):
        index = table["dimension"][dim]["category"]["index"]
        if set(index) != expected[dim] or sorted(index.values()) != list(range(size)):
            raise ValueError(f"Unexpected Eurostat coordinate set for {dim}.")
        axes.append(sorted(index, key=index.get))

    values, statuses = table["value"], table.get("status", {})
    by_year = {year: {} for year in YEARS}
    for index, row in enumerate(itertools.product(*axes)):
        coordinates = dict(zip(dims, row, strict=True))
        unit = coordinates["unit"]
        lookup = "af81l_million_eur" if unit == "MIO_EUR" else "af81l_pct_gdp"
        item = values.get(str(index)) if isinstance(values, dict) else values[index]
        flag = statuses.get(str(index)) if isinstance(statuses, dict) else statuses[index]
        by_year[int(coordinates["time"])][lookup] = None if item is None else Decimal(item)
        by_year[int(coordinates["time"])][lookup + "_status"] = flag
    for year, row in by_year.items():
        euro, ratio = row["af81l_million_eur"], row["af81l_pct_gdp"]
        if (euro is None) != (ratio is None) or (euro is not None and (euro <= 0 or ratio <= 0)):
            raise ValueError(f"Nonpositive or incomplete paired EDP observations at {year}.")
    if any(by_year[year]["af81l_million_eur"] is None for year in range(2022, 2026)):
        raise ValueError("The evaluation requires all published 2022-2025 EDP levels.")
    return by_year, table["updated"]


def digest(obj):
    content = json.dumps(obj, sort_keys=True, default=str, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(content).hexdigest()


def encode_decimals(value):
    if isinstance(value, Decimal) and value.is_finite():
        return float(value)
    raise TypeError(f"Expected a finite Decimal, got {value!r}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--edp", type=Path, help="Use archived Eurostat JSON.")
    parser.add_argument("--como", type=Path, help="Use archived Como HTML.")
    args = parser.parse_args()
    edp, updated = extract_edp(data_bytes(EDP_URL, args.edp))
    como = extract_como(data_bytes(COMO_URL, args.como))

    missing = [year for year, row in edp.items() if row["af81l_million_eur"] is None]
    reversals = []
    for y0, y1 in itertools.pairwise(YEARS):
        old, new = edp[y0], edp[y1]
        if old["af81l_million_eur"] is None or new["af81l_million_eur"] is None:
            continue
        stock_change = new["af81l_million_eur"] - old["af81l_million_eur"]
        share_change = new["af81l_pct_gdp"] - old["af81l_pct_gdp"]
        if stock_change * share_change < 0:
            reversals.append({"year": y1, "stock_change_million_eur": stock_change, "gdp_share_change_pp": share_change})
    old_arrears = como[2024]["overdue_unpaid_at_dec31_eur"]
    new_arrears = como[2025]["overdue_unpaid_at_dec31_eur"]

    report = {
        "problem_id": "SOC-20504",
        "sources": {
            "eurostat": {
                "url": EDP_URL, "updated": updated, "selected_cells_sha256": digest(edp),
                "scope": "Italy, general government (S13), annual end-December AF_81L trade credit and advances payable.",
            },
            "comune_di_como": {
                "url": COMO_URL, "selected_cells_sha256": digest(como),
                "scope": "Comune di Como's year-end disclosures only, matched to the weighted payment delay reported in the same disclosure.",
            },
        },
        "method": "Read Eurostat's amount and GDP-share series directly, preserving missing values. Find Como's December 31 lists with the explicit overdue-and-unpaid label and parse the local decimal format. Compute annual changes within each series only.",
        "eurostat_af81l_by_year": edp,
        "como_year_end_disclosures": como,
        "key_numbers": {
            "italy_af81l_missing_years": missing,
            "italy_2024_af81l_million_eur": edp[2024]["af81l_million_eur"],
            "italy_2025_af81l_million_eur": edp[2025]["af81l_million_eur"],
            "italy_2025_af81l_pct_gdp": edp[2025]["af81l_pct_gdp"],
            "euro_amount_and_gdp_share_opposite_direction_changes": reversals,
            "como_years_compared": len(como),
            "como_years_nonpositive_mean_delay_with_positive_arrears": sum(
                row["weighted_paid_invoice_delay_days"] <= 0 and row["overdue_unpaid_at_dec31_eur"] > 0
                for row in como.values()
            ),
            "como_years_strictly_early_mean_with_positive_arrears": sum(
                row["weighted_paid_invoice_delay_days"] < 0 and row["overdue_unpaid_at_dec31_eur"] > 0
                for row in como.values()
            ),
            "como_2024_overdue_eur": old_arrears,
            "como_2025_overdue_eur": new_arrears,
            "como_2025_overdue_change_eur": new_arrears - old_arrears,
            "como_2024_weighted_paid_invoice_delay_days": como[2024]["weighted_paid_invoice_delay_days"],
            "como_2025_weighted_paid_invoice_delay_days": como[2025]["weighted_paid_invoice_delay_days"],
        },
    }
    output = json.dumps(report, indent=2, default=encode_decimals, allow_nan=False) + "\n"
    RESULTS.write_text(output, encoding="utf-8")
    print(output, end="")


if __name__ == "__main__":
    main()
