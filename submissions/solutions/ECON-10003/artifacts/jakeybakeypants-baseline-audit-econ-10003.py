#!/usr/bin/env python3
"""Audit choice-set disclosure in revealed-preference tests."""

import argparse
import hashlib
import io
import itertools
import json
import random
import zipfile
from fractions import Fraction
from pathlib import Path
from urllib.request import Request, urlopen
from xml.etree import ElementTree


SOURCE = "https://www.revealedpreferences.org/assets/CodeAndData/Toolkit/4commodities.xlsx"
RESULTS = Path(__file__).with_name("jakeybakeypants-baseline-results-econ-10003.json")
GOODS = ("wine", "juice", "mms", "cash")
BUDGET_CENTS = 1000
SERIALIZATION_TOLERANCE = Fraction(1, 10**10)
ARMS = {
    "four_goods_exact": ((0, 1, 2, 3), Fraction(1)),
    "four_goods_e_0_95": ((0, 1, 2, 3), Fraction(95, 100)),
    "three_goods_cash_omitted": ((0, 1, 2), Fraction(1)),
    "wine_only": ((0,), Fraction(1)),
}
NULL_SEED = 10003
NULL_PANELS = 500


def read_source(local_path):
    if local_path is not None:
        return local_path.read_bytes()
    request = Request(SOURCE, headers={"User-Agent": "UnsolvedScience-ECON-10003/1.0"})
    with urlopen(request, timeout=30) as response:
        return response.read()


def worksheet(archive, path, strings):
    rows = []
    root = ElementTree.fromstring(archive.read(path))
    for record in root.findall(".//{*}sheetData/{*}row"):
        row = []
        for cell in record.findall("{*}c"):
            value = cell.find("{*}v")
            if value is None:
                continue
            text = value.text
            if cell.get("t") == "s":
                row.append(strings[int(text)])
            else:
                exact = Fraction(text)
                short = exact.limit_denominator(10000)
                row.append(short if abs(exact - short) <= SERIALIZATION_TOLERANCE else exact)
        if row:
            rows.append(row)
    return rows


def load_panel(raw):
    with zipfile.ZipFile(io.BytesIO(raw)) as archive:
        workbook = ElementTree.fromstring(archive.read("xl/workbook.xml"))
        sheets = {node.attrib["name"]: node for node in workbook.findall(".//{*}sheet")}
        rel_key = "{http://schemas.openxmlformats.org/officeDocument/2006/relationships}id"
        relations = {
            node.attrib["Id"]: node.attrib["Target"]
            for node in ElementTree.fromstring(archive.read("xl/_rels/workbook.xml.rels"))
        }
        strings_root = ElementTree.fromstring(archive.read("xl/sharedStrings.xml"))
        strings = ["".join(entry.itertext()).strip() for entry in strings_root.findall("{*}si")]
        prices_table, choices_table = (
            worksheet(archive, "xl/" + relations[sheets[name].attrib[rel_key]], strings)
            for name in ("p", "q_singles")
        )

    price_header, *prices = prices_table
    if price_header != ["obs", *GOODS] or [row[0] for row in prices] != [f"obs{i}" for i in range(1, 10)]:
        raise ValueError("Unexpected public price sheet structure.")
    price_vectors = [tuple(row[1:]) for row in prices]
    if any(len(row) != 4 or any(value <= 0 for value in row) or row[-1] != 1 for row in price_vectors):
        raise ValueError("Prices must be strictly positive and the cash price must be one.")

    header, *choices = choices_table
    expected_header = [f"{good}{i}" for i in range(1, 10) for good in ("wine", "juice", "mms", "Hicksian")]
    if header != expected_header or len(choices) != 104:
        raise ValueError("Unexpected public individual-choice sheet structure.")
    if any(len(row) != 36 or any(value < 0 for value in row) for row in choices):
        raise ValueError("Expected nine fully recorded nonnegative bundles per participant.")
    return price_vectors, [[tuple(row[i:i + 4]) for i in range(0, 36, 4)] for row in choices]


def dot(price, bundle):
    return sum(p * q for p, q in zip(price, bundle, strict=True))


def passes_garp(prices, bundles, indices, efficiency):
    """Apply transitive closure to weak affordability, then test strict reversals."""
    p_rows = [tuple(row[k] for k in indices) for row in prices]
    q_rows = [tuple(row[k] for k in indices) for row in bundles]
    cross_cost = [[dot(price, bundle) for bundle in q_rows] for price in p_rows]
    cutoffs = [efficiency * costs[i] for i, costs in enumerate(cross_cost)]
    n = len(prices)
    reachable = [
        (1 << i) | sum(1 << j for j in range(n) if j != i and cross_cost[i][j] <= cutoffs[i])
        for i in range(n)
    ]
    for j in range(n):
        for i in range(n):
            if reachable[i] & (1 << j):
                reachable[i] |= reachable[j]
    return all(
        cross_cost[j][i] >= cutoffs[j]
        for i in range(n)
        for j in range(n)
        if reachable[i] & (1 << j)
    )


def score_arms(prices, panels):
    return {
        name: {
            "panels": len(panels),
            "passing": sum(passes_garp(prices, bundles, goods, efficiency) for bundles in panels),
        }
        for name, (goods, efficiency) in ARMS.items()
    }


def random_panels(prices):
    """Allocate 1,000 whole cents randomly to four goods on each actual budget."""
    rng = random.Random(NULL_SEED)
    panels = []
    for _ in range(NULL_PANELS):
        bundles = []
        for price in prices:
            cuts = [0, *sorted(rng.sample(range(BUDGET_CENTS + 3), 3)), BUDGET_CENTS + 2]
            cents = [cuts[1], cuts[2] - cuts[1] - 1, cuts[3] - cuts[2] - 1, cuts[4] - cuts[3]]
            bundles.append(tuple(Fraction(amount, 1) / p for amount, p in zip(cents, price, strict=True)))
        panels.append(bundles)
    if any(dot(price, bundle) != BUDGET_CENTS for panel in panels for price, bundle in zip(prices, panel, strict=True)):
        raise ValueError("Invalid simulated budget allocation.")
    return panels


def order_control(prices):
    rankings = list(itertools.permutations((1, 2, 3)))
    items = list(itertools.product((0, 1), repeat=3))
    all_items = (1, 1, 1)
    stipulated_orders = 0
    all_affordable = 0
    for price in prices:
        affordable = [basket for basket in items if dot(price[:3], basket) <= BUDGET_CENTS]
        if all_items in affordable:
            all_affordable += 1
        stipulated_orders += sum(
            max(affordable, key=lambda basket: dot(weights, basket)) == all_items
            for weights in rankings
        )
    return {
        "observed_price_menus_in_binary_counterfactual": len(prices),
        "menus_one_of_each_is_jointly_affordable": all_affordable,
        "strict_utility_rankings_considered_per_menu": len(rankings),
        "ranking_and_menu_pairs_selecting_all_three": stipulated_orders,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workbook", type=Path, help="Use an archived copy of the public workbook.")
    args = parser.parse_args()
    raw = read_source(args.workbook)
    prices, panels = load_panel(raw)
    expenditure = [[dot(price, bundle) for price, bundle in zip(prices, panel, strict=True)] for panel in panels]
    costs = list(itertools.chain.from_iterable(expenditure))
    reconciled = [panel for panel, row in zip(panels, expenditure, strict=True) if all(v == BUDGET_CENTS for v in row)]
    audit = score_arms(prices, reconciled)
    null = score_arms(prices, random_panels(prices))
    numbers = {
        "individual_panels": len(panels),
        "rounds_per_panel": len(prices),
        "total_choice_rows": len(costs),
        "nominal_budget_cents": BUDGET_CENTS,
        "rows_below_nominal_budget": sum(v < BUDGET_CENTS for v in costs),
        "rows_above_nominal_budget": sum(v > BUDGET_CENTS for v in costs),
        "rows_at_nominal_budget": sum(v == BUDGET_CENTS for v in costs),
        "min_recorded_spend_cents": float(min(costs)),
        "max_recorded_spend_cents": float(max(costs)),
        "complete_budget_reconciled_panels": len(reconciled),
        "empirical_garp": audit,
        "null_garp": null,
        "order_counterfactual": order_control(prices),
    }
    report = {
        "problem_id": "ECON-10003",
        "source": {"url": SOURCE, "workbook_sha256": hashlib.sha256(raw).hexdigest(), "sheets": ["p", "q_singles"]},
        "goods": GOODS,
        "prices_cents_per_workbook_unit": [[str(v) for v in row] for row in prices],
        "method": {
            "rounding": "Reconstruct small written fractions only inside 1e-10 serialization tolerance, then use exact rational comparisons.",
            "garp": "A bundle reveals weak preference over bundles costing at most e times its own expenditure at its own prices. A strict reverse affordability against the transitive closure rejects the panel.",
            "eligibility": "Every round must spend exactly the stated 1,000 cents on the full recorded bundle after serialization normalization. Coverage failures are reported separately.",
            "null": "Independent uniform draws over weak compositions of 1,000 indivisible cents among four goods at each observed price vector, with resulting quantities equal to allocated cents divided by price.",
            "null_seed": NULL_SEED,
            "order_counterfactual": "For each observed price menu, offer up to one unit per product without leftovers or time costs in utility. All six positive, strict additive preference rankings choose all three when that bundle is affordable. No purchase sequence or rankings are recorded by the source.",
        },
        "key_numbers": numbers,
    }
    text = json.dumps(report, indent=2, allow_nan=False) + "\n"
    RESULTS.write_text(text, encoding="utf-8")
    print(text, end="")


if __name__ == "__main__":
    main()
