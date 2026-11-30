"""Test missing-text selection and majority accuracy in public review records."""

import argparse
from collections import Counter
import csv
import hashlib
import io
import json
from math import log
from pathlib import Path
import re
import unicodedata
from urllib.request import Request, urlopen

SOURCE = (
    "https://huggingface.co/datasets/Censius-AI/ECommerce-Women-Clothing-Reviews/"
    "resolve/3672e79ba668a1083fd15c336d0de25303fc18ce/"
    "Womens%20Clothing%20E-Commerce%20Reviews.csv?download=true"
)
SHA256 = "dab24976b7abf58331cdccfc38eda839303f0e0b788447e37b6bed8c8e9230da"
RESULT = Path(__file__).with_name("jakeybakeypants-baseline-results-soc-20643.json")
LABELS = ("low_rating_1_2", "middle_rating_3", "high_rating_4_5")
HOLDOUT_DEPARTMENT = "Dresses"
TOKEN = re.compile(r"[a-z]+(?:'[a-z]+)?")


def load(args):
    if args.input is None:
        request = Request(SOURCE, headers={"User-Agent": "UnsolvedScience/1.0"})
        with urlopen(request, timeout=120) as response:
            raw = response.read()
    else:
        raw = args.input.read_bytes()
    if hashlib.sha256(raw).hexdigest() != SHA256:
        raise ValueError("Review data differ from the pinned CSV")
    rows = []
    reader = csv.DictReader(io.StringIO(raw.decode("utf-8-sig")))
    for row in reader:
        stars = int(row["Rating"])
        recommend = int(row["Recommended IND"])
        if stars not in range(1, 6) or recommend not in (0, 1):
            raise ValueError("Encountered a label outside the source codebook")
        review = unicodedata.normalize("NFKC", row["Review Text"]).casefold()
        review = " ".join(review.split())
        target = 0 if stars < 3 else 1 if stars == 3 else 2
        rows.append((int(row["Clothing ID"]), row["Department Name"], review, stars, recommend, target))
    return rows


def selection(rows):
    subsets = {
        "all_reviews": rows,
        "nonempty_review_body": [row for row in rows if row[2]],
        "empty_review_body": [row for row in rows if not row[2]],
    }
    summary = {}
    for name, part in subsets.items():
        n = len(part)
        high_rating = sum(row[3] >= 4 for row in part)
        recommended = sum(row[4] for row in part)
        discordant = sum((row[3] >= 4) != row[4] for row in part)
        summary[name] = {
            "n": n,
            "n_high_rating": high_rating,
            "n_recommended": recommended,
            "high_rating_pct": round(100 * high_rating / n, 6),
            "recommendation_pct": round(100 * recommended / n, 6),
            "n_rating_recommendation_disagreements": discordant,
        }
    middles = [row for row in rows if row[3] == 3]
    summary["middle_rating"] = {
        "n": len(middles),
        "n_recommended": sum(row[4] for row in middles),
    }
    return summary


def product_bucket(product):
    digest = hashlib.sha256(str(product).encode("ascii")).digest()
    return int.from_bytes(digest, byteorder="big") % 5


def split(rows):
    group = {row[0] for row in rows if row[1] == HOLDOUT_DEPARTMENT}
    parts = {name: [] for name in ("development", "development_validation", "unseen_product",
                                  "unseen_department")}
    for row in rows:
        if not row[2]:
            continue
        product, department = row[:2]
        if product in group:
            if department == HOLDOUT_DEPARTMENT:
                parts["unseen_department"].append(row)
        else:
            bucket = product_bucket(product)
            name = ("development" if bucket < 3 else
                    "development_validation" if bucket == 3 else "unseen_product")
            parts[name].append(row)

    higher_priority = set()
    for name in ("unseen_department", "unseen_product", "development_validation", "development"):
        parts[name] = [row for row in parts[name] if row[2] not in higher_priority]
        higher_priority.update(row[2] for row in parts[name])
    return parts


def fit_naive_bayes(rows):
    vocab_counts = Counter()
    class_tokens = [Counter() for _ in LABELS]
    n_docs = [0] * len(LABELS)
    for row in rows:
        tokens = Counter(TOKEN.findall(row[2]))
        i = row[-1]
        n_docs[i] += 1
        class_tokens[i].update(tokens)
        vocab_counts.update(tokens)

    vocabulary = {word for word, count in vocab_counts.items() if count >= 3}
    log_prior = [log(count / len(rows)) for count in n_docs]
    denominators = [sum(counts[word] for word in vocabulary) + len(vocabulary)
                    for counts in class_tokens]
    weights = [
        {word: log((counts[word] + 1) / denominator) for word in vocabulary}
        for counts, denominator in zip(class_tokens, denominators)
    ]

    def predict(text):
        tokens = Counter(token for token in TOKEN.findall(text) if token in vocabulary)
        scores = [prior + sum(weights[i][word] * count for word, count in tokens.items())
                  for i, prior in enumerate(log_prior)]
        return max(range(len(LABELS)), key=scores.__getitem__)
    return predict, max(range(len(LABELS)), key=n_docs.__getitem__)


def measure(rows, predictor):
    confusion = [[0] * len(LABELS) for _ in LABELS]
    for row in rows:
        confusion[row[-1]][predictor(row[2])] += 1
    f1 = []
    for i, cells in enumerate(confusion):
        predictions = sum(other[i] for other in confusion)
        f1.append(2 * cells[i] / (sum(cells) + predictions))
    return {
        "n": len(rows),
        "class_order": list(LABELS),
        "confusion_actual_by_predicted": confusion,
        "accuracy_pct": round(100 * sum(row[i] for i, row in enumerate(confusion)) / len(rows), 6),
        "macro_f1_pct": round(100 * sum(f1) / len(f1), 6),
        "low_rating_recall_pct": round(100 * confusion[0][0] / sum(confusion[0]), 6),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path, help="Read a local copy of the pinned CSV")
    parser.add_argument("--output", type=Path, default=RESULT)
    args = parser.parse_args()
    rows = load(args)
    parts = split(rows)
    model, majority = fit_naive_bayes(parts["development"])
    key_numbers = {
        "coverage_and_proxy_disagreement": selection(rows),
        "partitions": {name: {"n_nonempty_rows": len(part),
                              "n_product_ids": len({row[0] for row in part})}
                       for name, part in parts.items()},
        "baselines": {
            name: {"always_predict_development_majority": measure(parts[name], lambda _: majority),
                   "unigram_multinomial_naive_bayes": measure(parts[name], model)}
            for name in ("unseen_product", "unseen_department")
        },
    }
    report = {
        "problem_id": "SOC-20643",
        "source": {"url": SOURCE, "sha256": SHA256},
        "scope": "Customer-entered ratings and recommendations among anonymized clothing review records. Review body text is the only predictor. Does not estimate customer-population satisfaction.",
        "holdout_department": HOLDOUT_DEPARTMENT,
        "key_numbers": key_numbers,
    }
    args.output.write_text(json.dumps(report, indent=2, allow_nan=False) + "\n", encoding="utf-8")
    print(args.output)


if __name__ == "__main__":
    main()
