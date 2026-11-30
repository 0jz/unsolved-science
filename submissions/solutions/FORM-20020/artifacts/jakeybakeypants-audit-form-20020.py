#!/usr/bin/env python3
"""Deterministic anti-loophole audit & time-series benchmark check for FORM-20020.

Audits Casolaro et al. (2023), "Deep Learning for Time Series Forecasting:
Advances and Open Problems" (Information, doi:10.3390/info14110598) against
its catalog spec (tier1_formal / exact_numeric_verifier, AI & ML).

Uses only Python 3.12 standard library. Demonstrates:
1) Live Crossref, OpenAlex, and arXiv provenance checks (DL survey review).
2) Overlapping-window shuffle leakage & look-ahead standardization: on a
   non-stationary seasonal random-walk series (N=1200, L=24, H=12), random-
   shuffled window splitting gives artificially low RMSE compared to strict
   chronological walk-forward evaluation.
3) Persistence & Seasonal-Naive dominance (MASE > 1 despite high R^2): an OLS
   direct predictor can look strong on R^2 yet score MASE > 1.0 (worse than
   zero-parameter Seasonal Naive) under regime drift.
"""

from __future__ import annotations

import json
import math
import random
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from typing import Any

DOI = "10.3390/info14110598"
SEED = 20020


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
            "search_query": 'ti:"Are Transformers Effective for Time Series Forecasting"',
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


def solve_ridge(X: list[list[float]], y: list[float], l2: float = 1e-2) -> list[float]:
    """Closed-form Ridge regression via Gaussian elimination (stdlib only)."""
    d = len(X[0])
    ata = [[(l2 if i == j else 0.0) for j in range(d)] for i in range(d)]
    aty = [0.0] * d
    for row, target in zip(X, y):
        for i in range(d):
            aty[i] += row[i] * target
            for j in range(d):
                ata[i][j] += row[i] * row[j]
    aug = [ata[i][:] + [aty[i]] for i in range(d)]
    for col in range(d):
        piv = max(range(col, d), key=lambda r: abs(aug[r][col]))
        aug[col], aug[piv] = aug[piv], aug[col]
        div = aug[col][col]
        for k in range(col, d + 1):
            aug[col][k] /= div
        for r in range(d):
            if r != col:
                fac = aug[r][col]
                for k in range(col, d + 1):
                    aug[r][k] -= fac * aug[col][k]
    return [aug[i][d] for i in range(d)]


def run_forecast_audit(
    n_steps: int = 1200, period: int = 24, lookback: int = 24, horizon: int = 12
) -> dict[str, Any]:
    """Compare window-shuffle leakage vs chronological split & seasonal-naive baseline."""
    rng = random.Random(SEED)
    # Non-stationary seasonal random walk with regime drift shift in final 30%
    series: list[float] = []
    level = 10.0
    for t in range(n_steps):
        drift = 0.04 if t < int(0.7 * n_steps) else 0.22
        level += drift + rng.gauss(0.0, 0.35)
        seas = 4.0 * math.sin(2.0 * math.pi * t / period) + 1.2 * math.cos(
            4.0 * math.pi * t / period
        )
        series.append(level + seas + rng.gauss(0.0, 0.2))

    # Build sliding windows predicting x[t + horizon - 1] from last `lookback` lags + bias
    windows: list[tuple[list[float], float, float, float]] = []
    for t in range(lookback, n_steps - horizon + 1):
        x = [1.0] + [series[t - lookback + i] for i in range(lookback)]
        y_true = series[t + horizon - 1]
        y_persist = series[t - 1]
        y_snaive = series[t + horizon - 1 - period]
        windows.append((x, y_true, y_persist, y_snaive))

    def eval_split(
        train_w: list[tuple[list[float], float, float, float]],
        test_w: list[tuple[list[float], float, float, float]],
    ) -> dict[str, float]:
        # Standardize features using ONLY train_w statistics (except bias at idx 0)
        d = len(train_w[0][0])
        means = [0.0] * d
        stds = [1.0] * d
        for j in range(1, d):
            col = [w[0][j] for w in train_w]
            m = sum(col) / len(col)
            s = math.sqrt(sum((v - m) ** 2 for v in col) / len(col)) or 1.0
            means[j] = m
            stds[j] = s

        def norm(row: list[float]) -> list[float]:
            return [1.0] + [(row[j] - means[j]) / stds[j] for j in range(1, d)]

        w_coef = solve_ridge([norm(w[0]) for w in train_w], [w[1] for w in train_w])
        preds = [sum(c * v for c, v in zip(w_coef, norm(w[0]))) for w in test_w]
        y_tr = [w[1] for w in test_w]
        y_per = [w[2] for w in test_w]
        y_sn = [w[3] for w in test_w]

        def metrics(y_hat: list[float]) -> tuple[float, float, float]:
            n = len(y_tr)
            mse = sum((yh - yt) ** 2 for yh, yt in zip(y_hat, y_tr)) / n
            mae = sum(abs(yh - yt) for yh, yt in zip(y_hat, y_tr)) / n
            ym = sum(y_tr) / n
            sst = sum((yt - ym) ** 2 for yt in y_tr)
            r2 = 1.0 - (sum((yh - yt) ** 2 for yh, yt in zip(y_hat, y_tr)) / sst)
            return math.sqrt(mse), mae, r2

        r_model, m_model, r2_model = metrics(preds)
        r_per, m_per, _ = metrics(y_per)
        r_sn, m_sn, _ = metrics(y_sn)
        return {
            "linear_ridge_rmse": round(r_model, 4),
            "linear_ridge_mae": round(m_model, 4),
            "linear_ridge_r2": round(r2_model, 4),
            "persistence_rmse": round(r_per, 4),
            "seasonal_naive_rmse": round(r_sn, 4),
            "seasonal_naive_mae": round(m_sn, 4),
            "mase_vs_seasonal_naive": round(m_model / m_sn, 4),
        }

    # 1) Chronological split (first 70% train, last 30% test, excluding boundary overlap)
    cut = int(0.7 * len(windows))
    chrono_res = eval_split(windows[: cut - horizon - lookback], windows[cut:])

    # 2) Leaky random-shuffled window split (70/30 random over overlapping windows)
    shuffled = list(windows)
    rng.shuffle(shuffled)
    shuf_res = eval_split(shuffled[:cut], shuffled[cut:])

    return {
        "n_steps": n_steps,
        "lookback": lookback,
        "horizon": horizon,
        "leaky_shuffled_windows": shuf_res,
        "strict_chronological_split": chrono_res,
        "leakage_rmse_inflation_factor": round(
            chrono_res["linear_ridge_rmse"] / shuf_res["linear_ridge_rmse"], 2
        ),
    }


def main() -> None:
    report = {
        "problem_id": "FORM-20020",
        "doi": DOI,
        "live_metadata": fetch_live_metadata(),
        "forecast_leakage_and_baseline_audit": run_forecast_audit(),
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()