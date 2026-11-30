#!/usr/bin/env python3
"""Deterministic anti-loophole audit & imbalanced-learning benchmark for FORM-20016.

Audits Lopez et al. (2012), "Analysis of preprocessing vs. cost-sensitive
learning for imbalanced classification. Open problems on intrinsic data
characteristics" (Expert Systems with Applications, doi:10.1016/j.eswa.2011.12.043).

Uses only Python 3.12 standard library. Demonstrates:
1) Live Crossref, OpenAlex, and arXiv provenance checks.
2) Exact accuracy / ROC-vs-PR precision-collapse arithmetic at 99:1 imbalance.
3) Leaky SMOTE-before-split vs leak-free SMOTE-inside-fold vs cost-sensitive
   Bayes-optimal thresholding on an overlapping small-disjunct 98:2 dataset
   (5-fold stratified CV, fixed seed 20016, 3-NN classifier).
4) Exact prior-shift probability distortion under 1:1 oversampling (Brier score).
"""

from __future__ import annotations

import json
import math
import random
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from typing import Any

DOI = "10.1016/j.eswa.2011.12.043"
SEED = 20016


def fetch_json(url: str, timeout: float = 15.0) -> dict[str, Any]:
    req = urllib.request.Request(
        url, headers={"User-Agent": "unsolved-science-spec-audit/1.0"}
    )
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return json.loads(resp.read().decode("utf-8"))


def fetch_live_metadata() -> dict[str, Any]:
    cr = fetch_json(f"https://api.crossref.org/works/{DOI}")["message"]
    oa = fetch_json(f"https://api.openalex.org/works/https://doi.org/{DOI}")

    query = urllib.parse.urlencode(
        {
            "search_query": 'all:"imbalanced" AND all:"SMOTE" AND all:"cost-sensitive"',
            "start": 0,
            "max_results": 2,
            "sortBy": "relevance",
        }
    )
    req = urllib.request.Request(
        f"https://export.arxiv.org/api/query?{query}",
        headers={"User-Agent": "unsolved-science-spec-audit/1.0"},
    )
    with urllib.request.urlopen(req, timeout=15.0) as resp:
        xml_data = resp.read().decode("utf-8")
    root = ET.fromstring(xml_data)
    ns = {"atom": "http://www.w3.org/2005/Atom"}
    arxiv_hits = [
        {
            "id": (e.findtext("atom:id", "", ns) or "").strip(),
            "title": " ".join((e.findtext("atom:title", "", ns) or "").split()),
        }
        for e in root.findall("atom:entry", ns)
    ]

    return {
        "crossref": {
            "title": cr.get("title", [""])[0],
            "journal": cr.get("container-title", [""])[0],
            "published_parts": cr.get("published", {}).get("date-parts", [[]])[0],
            "type": cr.get("type"),
            "is_referenced_by_count": cr.get("is-referenced-by-count"),
        },
        "openalex": {
            "id": oa.get("id"),
            "type": oa.get("type"),
            "cited_by_count": oa.get("cited_by_count"),
            "topics": [
                {
                    "id": t.get("id", "").rsplit("/", 1)[-1],
                    "name": t.get("display_name"),
                    "subfield": t.get("subfield", {}).get("display_name"),
                }
                for t in oa.get("topics", [])[:3]
            ],
        },
        "arxiv_related": arxiv_hits,
    }


def exact_imbalance_metric_audit() -> dict[str, Any]:
    """Exact algebraic demonstration of accuracy & ROC-vs-PR collapse at 99:1."""
    pi = 0.01  # 1% minority positives
    # 1) All-negative trivial baseline
    trivial_acc = 1.0 - pi
    # 2) Classifier with TPR=0.80, FPR=0.05
    tpr, fpr = 0.80, 0.05
    prec = (pi * tpr) / (pi * tpr + (1.0 - pi) * fpr)
    f1 = 2.0 * prec * tpr / (prec + tpr)
    # 3) Exact prior-shift calibration distortion when oversampling pi=0.02 -> 0.50
    pi0, pi_os = 0.02, 0.50
    # True posterior p=0.05 becomes inflated p_tilde under 1:1 oversampling
    p_true = 0.05
    odds_true = p_true / (1.0 - p_true)
    odds_os = odds_true * (pi_os / (1.0 - pi_os)) / (pi0 / (1.0 - pi0))
    p_os = odds_os / (1.0 + odds_os)
    return {
        "imbalance_ratio": "99:1 (pi=0.01)",
        "all_negative_exact_accuracy": round(trivial_acc, 4),
        "all_negative_exact_f1": 0.0,
        "tpr_080_fpr_005_exact_precision": round(prec, 4),
        "tpr_080_fpr_005_exact_f1": round(f1, 4),
        "oversampling_prior_shift_p002_to_050_inflates_005_to": round(p_os, 4),
    }


def make_overlapping_disjunct_dataset(
    n_maj: int = 980, n_min: int = 20, d: int = 2
) -> list[tuple[tuple[float, float], int]]:
    """Generate 98:2 dataset with small disjuncts & class overlap (Lopez et al. 2012)."""
    rng = random.Random(SEED)
    pts: list[tuple[tuple[float, float], int]] = []
    # Majority cloud centered at (0, 0), std=1.15
    for _ in range(n_maj):
        pts.append(((rng.gauss(0.0, 1.15), rng.gauss(0.0, 1.15)), 0))
    # Two small overlapping minority disjuncts at (1.5, 0.8) and (-1.4, -0.9), std=0.65
    centers = [(1.5, 0.8), (-1.4, -0.9)]
    for i in range(n_min):
        cx, cy = centers[i % 2]
        pts.append(((rng.gauss(cx, 0.65), rng.gauss(cy, 0.65)), 1))
    return pts


def smote_oversample(
    train_pts: list[tuple[tuple[float, float], int]],
    target_ratio: float,
    rng: random.Random,
    k_nn: int = 3,
) -> list[tuple[tuple[float, float], int]]:
    """Pure-Python 2D SMOTE on minority class."""
    min_pts = [p for p, y in train_pts if y == 1]
    maj_cnt = sum(1 for _, y in train_pts if y == 0)
    desired_min = int(round(maj_cnt * target_ratio))
    n_syn = max(0, desired_min - len(min_pts))
    if not min_pts or n_syn == 0:
        return list(train_pts)
    out = list(train_pts)
    for s in range(n_syn):
        x = min_pts[s % len(min_pts)]
        dists = sorted(
            (
                ((x[0] - q[0]) ** 2 + (x[1] - q[1]) ** 2, q)
                for q in min_pts
                if q is not x
            ),
            key=lambda t: t[0],
        )
        nbrs = [q for _, q in dists[: min(k_nn, len(dists))]]
        q = nbrs[rng.randrange(len(nbrs))] if nbrs else x
        lam = rng.random()
        syn = (x[0] + lam * (q[0] - x[0]), x[1] + lam * (q[1] - x[1]))
        out.append((syn, 1))
    return out


def knn_prob(
    train_pts: list[tuple[tuple[float, float], int]],
    x: tuple[float, float],
    k: int = 9,
) -> float:
    dists = sorted(
        (((x[0] - p[0]) ** 2 + (x[1] - p[1]) ** 2, y) for p, y in train_pts),
        key=lambda t: t[0],
    )
    return sum(y for _, y in dists[:k]) / k


def eval_predictions(y_true: list[int], y_prob: list[float], thresh: float) -> dict[str, float]:
    tp = fp = fn = tn = 0
    brier = 0.0
    for yt, yp in zip(y_true, y_prob):
        brier += (yp - yt) ** 2
        pred = 1 if yp >= thresh else 0
        if pred == 1 and yt == 1:
            tp += 1
        elif pred == 1 and yt == 0:
            fp += 1
        elif pred == 0 and yt == 1:
            fn += 1
        else:
            tn += 1
    prec = tp / (tp + fp) if (tp + fp) > 0 else 0.0
    rec = tp / (tp + fn) if (tp + fn) > 0 else 0.0
    f1 = 2 * prec * rec / (prec + rec) if (prec + rec) > 0 else 0.0
    # Cost matrix: c_FN = 10, c_FP = 1 (expected cost per 1000 samples)
    cost_per_1000 = (10.0 * fn + 1.0 * fp) / len(y_true) * 1000.0
    return {
        "precision": round(prec, 4),
        "recall": round(rec, 4),
        "f1": round(f1, 4),
        "brier": round(brier / len(y_true), 5),
        "cost_per_1000_fn10_fp1": round(cost_per_1000, 2),
    }


def cv_leakage_vs_cost_sensitive_audit() -> dict[str, Any]:
    """5-fold stratified CV comparing leaky SMOTE, clean SMOTE, and cost-sensitive."""
    pts = make_overlapping_disjunct_dataset()
    rng = random.Random(SEED + 3)
    maj = [p for p in pts if p[1] == 0]
    min_ = [p for p in pts if p[1] == 1]
    rng.shuffle(maj)
    rng.shuffle(min_)
    folds: list[list[tuple[tuple[float, float], int]]] = [[] for _ in range(5)]
    for i, p in enumerate(maj):
        folds[i % 5].append(p)
    for i, p in enumerate(min_):
        folds[i % 5].append(p)

    # 1) Leaky SMOTE-before-split (oversample whole dataset, then 5-fold CV on augmented pool)
    rng_leak = random.Random(SEED + 10)
    leaky_all = smote_oversample(pts, target_ratio=0.5, rng=rng_leak)
    rng_leak.shuffle(leaky_all)
    l_folds = [leaky_all[i::5] for i in range(5)]
    y_t_leak, y_p_leak = [], []
    for k in range(5):
        test = l_folds[k]
        train = [p for j in range(5) if j != k for p in l_folds[j]]
        for x, y in test:
            y_t_leak.append(y)
            y_p_leak.append(knn_prob(train, x))

    # 2) Clean SMOTE-inside-fold (only oversample training fold; evaluate on real untouched test fold)
    # 3) Cost-sensitive Bayes threshold (t* = c_FP / (c_FP + c_FN) = 1/11 = 0.0909) on unresampled data
    y_t_clean, y_p_smote, y_p_cs = [], [], []
    rng_clean = random.Random(SEED + 20)
    for k in range(5):
        test = folds[k]
        train = [p for j in range(5) if j != k for p in folds[j]]
        train_smote = smote_oversample(train, target_ratio=0.5, rng=rng_clean)
        for x, y in test:
            y_t_clean.append(y)
            y_p_smote.append(knn_prob(train_smote, x))
            y_p_cs.append(knn_prob(train, x))

    return {
        "leaky_smote_before_split_thresh_0_5": eval_predictions(y_t_leak, y_p_leak, 0.5),
        "clean_smote_inside_fold_thresh_0_5": eval_predictions(y_t_clean, y_p_smote, 0.5),
        "naive_unresampled_thresh_0_5": eval_predictions(y_t_clean, y_p_cs, 0.5),
        "cost_sensitive_bayes_thresh_1_11": eval_predictions(y_t_clean, y_p_cs, 1.0 / 11.0),
    }


def main() -> None:
    report = {
        "problem_id": "FORM-20016",
        "doi": DOI,
        "live_metadata": fetch_live_metadata(),
        "exact_imbalance_metric_audit": exact_imbalance_metric_audit(),
        "cv_leakage_vs_cost_sensitive_audit": cv_leakage_vs_cost_sensitive_audit(),
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
