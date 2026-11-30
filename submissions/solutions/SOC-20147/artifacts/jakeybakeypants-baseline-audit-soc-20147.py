"""Audit overlap and ranking changes in two PLOS article-usage windows."""
import argparse
import hashlib
import json
import math
from pathlib import Path
from statistics import median
from urllib.parse import urlencode
from urllib.request import urlopen

SOURCE = "https://api.plos.org/search"
JOURNALS = ("PLoSBiology", "PLoSCompBiol")
YEARS = (2015, 2024)
ALL = "counter_total_all"
RECENT = "counter_total_month"
FIELDS = ("id", "journal_key", "publication_date", ALL, RECENT, "alm_twitterCount")
OUTPUT = Path(__file__).with_name("jakeybakeypants-baseline-results-soc-20147.json")
FILTER = " OR ".join(f"[{y}-03-01T00:00:00Z TO {y}-03-14T23:59:59Z]" for y in YEARS)
URL = SOURCE + "?" + urlencode({
    "q": f"publication_date:({FILTER})",
    "fq": 'doc_type:full AND article_type:"research article" AND journal_key:('
          + " OR ".join(JOURNALS) + ")",
    "fl": ",".join(FIELDS),
    "rows": 100,
    "sort": "id asc",
    "wt": "json",
})


def live_rows():
    with urlopen(URL, timeout=45) as response:
        data = json.load(response)["response"]
    if not 0 < data["numFound"] <= 100 or len(data["docs"]) != data["numFound"]:
        raise ValueError("Expected one complete page of the bounded PLOS cohort")
    return data["docs"]


def normalize(raw_rows):
    normalized = []
    seen = set()
    for row in sorted(raw_rows, key=lambda item: item["id"]):
        item = {key: row.get(key) for key in FIELDS}
        doi, journal, date = (item[key] for key in FIELDS[:3])
        if doi in seen or journal not in JOURNALS or int(date[:4]) not in YEARS:
            raise ValueError(f"Unexpected or duplicate PLOS article: {doi}")
        if not date[5:7] == "03" or not 1 <= int(date[8:10]) <= 14:
            raise ValueError(f"Publication date outside the cohort: {date}")
        if type(item[ALL]) is not int or type(item[RECENT]) is not int:
            raise ValueError(f"Unreported usage count: {doi}")
        if not 0 <= item[RECENT] <= item[ALL]:
            raise ValueError(f"Inconsistent usage windows: {doi}")
        seen.add(doi)
        normalized.append(item)
    return normalized


def top_ids(items, size, key):
    return {row["id"] for row in sorted(items, key=lambda row: (-key(row), row["id"]))[:size]}


def comparison(rows):
    size = math.ceil(len(rows) / 4)
    current = top_ids(rows, size, lambda row: row[RECENT])
    cumulative = top_ids(rows, size, lambda row: row[ALL])
    mixed = top_ids(rows, size, lambda row: row[ALL] + row[RECENT])
    overlap = sorted(cumulative & current)
    return {
        "articles": len(rows),
        "top_quartile_size": size,
        "overlap_all_time_and_last_30_days": len(overlap),
        "overlap_all_time_and_mixed": len(cumulative & mixed),
        "overlap_dois_all_time_and_last_30_days": overlap,
        "median_all_time_count": median(row[ALL] for row in rows),
        "median_last_30_days_count": median(row[RECENT] for row in rows),
        "last_30_days_views_recounted_by_sum": sum(row[RECENT] for row in rows),
        "twitter_field_zero_values": sum(row["alm_twitterCount"] == 0 for row in rows),
        "twitter_field_unreported_values": sum(row["alm_twitterCount"] is None for row in rows),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--snapshot", type=Path, help="Replay the captured article rows in a report")
    parser.add_argument("--output", type=Path, default=OUTPUT)
    args = parser.parse_args()
    raw_rows = live_rows() if args.snapshot is None else json.loads(args.snapshot.read_text())["rows"]
    rows = normalize(raw_rows)
    key_numbers = {"pooled": comparison(rows)}
    for year in YEARS:
        cohort = [row for row in rows if int(row["publication_date"][:4]) == year]
        if not cohort:
            raise ValueError(f"Empty publication cohort: {year}")
        key_numbers[str(year)] = comparison(cohort)
    report = {
        "problem_id": "SOC-20147",
        "source": URL,
        "normalized_rows_sha256": hashlib.sha256(
            json.dumps(rows, separators=(",", ":"), allow_nan=False).encode()
        ).hexdigest(),
        "method": "Rank the same articles using cumulative views, last-30-day views, and their sum. "
                  "Select the top ceil(n/4), tie-breaking by DOI in ascending order.",
        "key_numbers": key_numbers,
        "rows": rows,
    }
    args.output.write_text(json.dumps(report, indent=2, allow_nan=False) + "\n", encoding="utf-8")
    print(args.output)


if __name__ == "__main__":
    main()
