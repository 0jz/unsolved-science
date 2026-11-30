"""Test whether even a curated gazetteer link certifies LBA chronology."""
import csv
import hashlib
import io
import json
import re
from collections import defaultdict
from decimal import Decimal
from pathlib import Path
from urllib.request import urlopen

BASE = "https://zenodo.org/records/17128262/files/"
FILES = ("sites.csv", "site_period.csv", "chronological_periods.csv", "pleiades.csv")
OUTPUT = Path(__file__).with_name("jakeybakeypants-baseline-results-hum-20062.json")
URI = re.compile(r"https?://pleiades\.stoa\.org/+places/([0-9]+)/?")
LBA_TOKEN = re.compile(r"(?<![A-Z])LBA(?![A-Z])")
PANELS = {
    "development_provinces": ("Eskisehir", "Afyonkarahisar", "Manisa"),
    "coastal_holdout_provinces": ("Aydin", "Izmir", "Mugla", "Canakkale"),
    "inland_holdout_provinces": ("Denizli", "Kutahya", "Usak"),
}


def fetch_csv(name):
    url = BASE + name + "?download=1"
    with urlopen(url, timeout=45) as response:
        payload = response.read()
    entries = list(csv.DictReader(io.StringIO(payload.decode("utf-8-sig"), newline="")))
    return {"url": url, "sha256": hashlib.sha256(payload).hexdigest()}, entries


def summarize(ids, periods, unresolved_tags, links):
    linked = {i for i in ids if links[i]}
    explicit = {i for i in ids if "LBA" in periods[i]}
    targets = set().union(*(links[i] for i in ids))
    reverse = defaultdict(set)
    for site in linked:
        for target in links[site]:
            reverse[target].add(site)
    return {
        "atlas_site_records": len(ids),
        "sites_with_valid_pleiades_links": len(linked),
        "sites_with_explicit_controlled_LBA": len(explicit),
        "linked_without_explicit_controlled_LBA": len(linked - explicit),
        "linked_without_controlled_LBA_but_free_text_LBA_token": len(
            (linked - explicit) & unresolved_tags
        ),
        "sites_with_multiple_distinct_pleiades_ids": sum(len(links[i]) > 1 for i in ids),
        "distinct_pleiades_ids": len(targets),
        "pleiades_ids_linked_to_multiple_atlas_sites": sum(len(s) > 1 for s in reverse.values()),
    }


def main():
    sources, tables = {}, {}
    for name in FILES:
        sources[name], tables[name] = fetch_csv(name)
    sites = {row["id"]: row["province"] for row in tables["sites.csv"]}
    if len(sites) != len(tables["sites.csv"]):
        raise ValueError("Duplicate atlas site IDs")
    vocabulary = {
        Decimal(row["period_id"]): row["period_name"] for row in tables["chronological_periods.csv"]
    }
    if vocabulary.get(Decimal(3)) != "LBA":
        raise ValueError("Controlled LBA label changed")
    periods, links = defaultdict(set), defaultdict(set)
    unresolved = set()
    for row in tables["site_period.csv"]:
        site, period_id, name = row["site_number"], row["period_id"], row["period_name"]
        if site not in sites:
            raise ValueError("Orphan atlas chronology row")
        if period_id:
            controlled = vocabulary.get(Decimal(period_id))
            if controlled:
                periods[site].add(controlled)
                continue
        if LBA_TOKEN.search(name.upper()):
            unresolved.add(site)
    for row in tables["pleiades.csv"]:
        site = row["site_id"]
        match = URI.fullmatch(row["pleiades_id"])
        if site not in sites or match is None:
            raise ValueError("Malformed or orphan Pleiades link")
        links[site].add(match[1])
    key_numbers = {"atlas": summarize(set(sites), periods, unresolved, links)}
    for name, provinces in PANELS.items():
        ids = {site for site, province in sites.items() if province in provinces}
        key_numbers[name] = summarize(ids, periods, unresolved, links)
    report = {
        "problem_id": "HUM-20062",
        "sources": sources,
        "panels": PANELS,
        "definition": "Controlled period ID 3 (LBA) applies at site level. Uncontrolled tags "
                      "are flagged for expert review. Canonical Pleiades link counts use numeric IDs.",
        "key_numbers": key_numbers,
    }
    OUTPUT.write_text(json.dumps(report, indent=2, allow_nan=False) + "\n", encoding="utf-8")
    print(OUTPUT)


if __name__ == "__main__":
    main()
