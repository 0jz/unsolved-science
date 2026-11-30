"""Compare two dated D-PLACE constructs and test a monetary shortcut."""
import csv
import hashlib
import io
import json
from pathlib import Path
from urllib.request import urlopen

REVISION = "734044bf96880420d64156625e869c6d57a734a7"
ROOT = f"https://raw.githubusercontent.com/D-PLACE/dplace-dataset-sccs/{REVISION}/cldf/"
MONEY, MARKET = "SCCS17", "SCCS1733"
OUTPUT = Path(__file__).with_name("jakeybakeypants-baseline-results-econ-10013.json")


def load_table(file):
    url = ROOT + file
    with urlopen(url, timeout=55) as response:
        payload = response.read()
    return {"url": url, "sha256": hashlib.sha256(payload).hexdigest()}, csv.DictReader(
        io.StringIO(payload.decode("utf-8-sig"), newline="")
    )


def score(rows, threshold):
    outcomes = {name: 0 for name in ("tp", "fp", "fn", "tn")}
    for _, money, market, _, _ in rows:
        actual, predicted = market != 10, money >= threshold
        if actual:
            outcomes["tp" if predicted else "fn"] += 1
        else:
            outcomes["fp" if predicted else "tn"] += 1
    return {
        **outcomes,
        "accuracy": round((outcomes["tp"] + outcomes["tn"]) / len(rows), 6),
        "market_present_recall": round(outcomes["tp"] / (outcomes["tp"] + outcomes["fn"]), 6),
        "market_absent_recall": round(outcomes["tn"] / (outcomes["tn"] + outcomes["fp"]), 6),
    }


def main():
    source, observations = load_table("data.csv")
    catalog, listed = load_table("societies.csv")
    known_ids = {row["ID"] for row in listed}
    codes = {MONEY: {1, 2, 3, 4, 5}, MARKET: {10, 20, 21, 22}}
    by_variable = {key: {} for key in codes}
    for row in observations:
        variable, society = row["Var_ID"], row["Soc_ID"]
        if variable not in codes:
            continue
        token = row["Code_ID"].removeprefix(variable + "-")
        if token == "NA":
            continue
        code = int(token)
        if society not in known_ids or code not in codes[variable] or society in by_variable[variable]:
            raise ValueError(f"Unexpected code, society or duplicate: {variable}, {society}")
        by_variable[variable][society] = (code, row["year"], row["sub_case"])
    same_society = []
    aligned = []
    for society in sorted(by_variable[MONEY].keys() & by_variable[MARKET].keys()):
        money, money_year, money_subcase = by_variable[MONEY][society]
        market, market_year, market_subcase = by_variable[MARKET][society]
        pair = (society, money, market, money_year, market_year)
        same_society.append(pair)
        if money_year and money_year == market_year and money_subcase and money_subcase == market_subcase:
            aligned.append(pair)
    report = {
        "problem_id": "ECON-10013",
        "sources": {"CLDF_data": source, "CLDF_societies": catalog},
        "scope": "Compare only archived coded media of exchange and local-market exchange. "
                 "Equality of reported year and subcase aligns records but does not establish co-observation.",
        "key_numbers": {
            "total_SCCS_societies": len(known_ids),
            "coded_money_societies": len(by_variable[MONEY]),
            "coded_market_societies": len(by_variable[MARKET]),
            "paired_same_society": len(same_society),
            "paired_same_society_year_and_subcase": len(aligned),
            "same_society": {"any_exchange_medium": score(same_society, 2),
                             "coin_or_paper_currency": score(same_society, 4)},
            "same_society_year_and_subcase": {"any_exchange_medium": score(aligned, 2),
                                              "coin_or_paper_currency": score(aligned, 4)},
        },
    }
    OUTPUT.write_text(json.dumps(report, indent=2, allow_nan=False) + "\n", encoding="utf-8")
    print(OUTPUT)


if __name__ == "__main__":
    main()
