#!/usr/bin/env python3
"""Audit how row counts and region labels change catalog coverage conclusions."""
import argparse
from collections import Counter, defaultdict
import csv
import hashlib
import io
import json
from pathlib import Path
import re
from urllib.request import Request, urlopen

SOURCE = "https://zenodo.org/records/15725182/files/NHS2-metadata.csv?download=1"
SOURCE_SHA256 = "620b9f02ea918017fe393d2b370d54fb89161e9b823c938bd1451000518da411"
CONTEXTS = (
    "Dance", "Healing", "Love", "Lullaby", "Mourning", "Play",
    "Praise", "Procession", "Story", "Work",
)
OUTPUT = Path(__file__).with_name("jakeybakeypants-baseline-results-hum-20071.json")


def load_catalog(contents):
    if hashlib.sha256(contents).hexdigest() != SOURCE_SHA256:
        raise ValueError("Metadata checksum differs from the pinned Zenodo version")
    source = csv.DictReader(io.StringIO(contents.decode("utf-8-sig"), newline=""))
    if source.fieldnames != ["song", "type", "region", "glottocode"]:
        raise ValueError("Unexpected corpus schema")
    catalog = {}
    for row in source:
        song, context, region, code = (row[field] for field in source.fieldnames)
        if song in catalog or not re.fullmatch(r"NHS2-[0-9A-Z]+", song):
            raise ValueError(f"Duplicate or invalid record ID: {song}")
        if not region or region != region.strip() or context not in CONTEXTS:
            raise ValueError(f"Invalid region or context: {song}")
        if not re.fullmatch(r"[a-z0-9]{4}[0-9]{4}", code):
            raise ValueError(f"Invalid Glottocode: {song}")
        catalog[song] = (region, context, code)
    if len(catalog) != 1007:
        raise ValueError("Metadata row count differs from the pinned release")
    return catalog


def measures(catalog, regions):
    regions = set(regions)
    rows = Counter()
    codes = defaultdict(set)
    all_codes = set()
    for region, context, code in catalog.values():
        if region in regions:
            rows[region, context] += 1
            codes[region, context].add(code)
            all_codes.add(code)
    occupied = len(rows)
    depth = {threshold: sum(len(value) >= threshold for value in codes.values()) for threshold in (2, 3)}
    possible = len(regions) * len(CONTEXTS)
    depth_per_region = {
        region: sum(len(codes.get((region, context), ())) >= 3 for context in CONTEXTS)
        for region in sorted(regions)
    }
    weakest = min(depth_per_region.values())
    return {
        "rows": sum(rows.values()),
        "regions": len(regions),
        "global_distinct_glottocode_labels": len(all_codes),
        "possible_region_context_cells": possible,
        "cells_with_any_recording": occupied,
        "fraction_cells_with_any_recording": round(occupied / possible, 8),
        "cells_with_at_least_three_recordings": sum(n >= 3 for n in rows.values()),
        "cells_with_exactly_one_glottocode_label": occupied - depth[2],
        "cells_with_at_least_three_glottocode_labels": depth[3],
        "fraction_cells_with_at_least_three_glottocode_labels": round(depth[3] / possible, 8),
        "minimum_region_contexts_with_at_least_three_glottocode_labels": weakest,
        "regions_at_minimum_depth": [key for key, value in depth_per_region.items() if value == weakest],
    }


def add_aliases(catalog):
    rows_by_cell = defaultdict(list)
    for key, (region, context, _) in catalog.items():
        rows_by_cell[region, context].append(key)
    expanded = dict(catalog)
    for ids in rows_by_cell.values():
        if len({catalog[key][2] for key in ids}) == 1:
            source = min(ids)
            expanded[f"{source}-alias-1"] = catalog[source]
            expanded[f"{source}-alias-2"] = catalog[source]
    return expanded


def region_holdout(region):
    key = f"HUM-20071-B1|{region}".encode("utf-8")
    return int.from_bytes(hashlib.sha256(key).digest()[:8], "big") % 5 == 4


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path, help="Replay the pinned CSV from disk")
    parser.add_argument("--output", type=Path, default=OUTPUT)
    args = parser.parse_args()
    if args.input is None:
        request = Request(SOURCE, headers={"User-Agent": "UnsolvedScience-HUM-20071/1.0"})
        with urlopen(request, timeout=30) as response:
            contents = response.read()
    else:
        contents = args.input.read_bytes()
    catalog = load_catalog(contents)
    raw_regions = {region for region, _, _ in catalog.values()}
    # Sensitivity only. This mapping is not established by the flat file.
    alias_sensitivity = {
        key: ("Plains and Plateau" if region == "Plains" else region, context, code)
        for key, (region, context, code) in catalog.items()
    }
    sensitivity_regions = {region for region, _, _ in alias_sensitivity.values()}
    heldout = {region for region in raw_regions if region_holdout(region)}
    expanded = add_aliases(catalog)
    report = {
        "problem_id": "HUM-20071",
        "source": SOURCE,
        "source_sha256": SOURCE_SHA256,
        "fixed_contexts": list(CONTEXTS),
        "raw_region_labels": sorted(raw_regions),
        "heldout_region_labels": sorted(heldout),
        "key_numbers": {
            "raw_label_grid": measures(catalog, raw_regions),
            "unverified_plains_alias_sensitivity": measures(alias_sensitivity, sensitivity_regions),
            "synthetic_record_alias_control": measures(expanded, raw_regions),
            "synthetic_record_aliases_added": len(expanded) - len(catalog),
            "raw_label_development_panel": measures(catalog, raw_regions - heldout),
            "raw_label_geographic_holdout_panel": measures(catalog, heldout),
        },
    }
    document = json.dumps(report, indent=2, sort_keys=True, allow_nan=False) + "\n"
    args.output.write_text(document, encoding="utf-8")
    print(document, end="")


if __name__ == "__main__":
    main()
