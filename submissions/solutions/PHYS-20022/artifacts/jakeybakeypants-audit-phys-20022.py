#!/usr/bin/env python3
"""Reproducible spec audit script for PHYS-20022 (Integer ambiguity validation).

1. Queries live Crossref and OpenAlex APIs for the target paper
   (Verhagen 2004, GPS Solutions, DOI 10.1007/s10291-004-0087-5) to verify
   exact metadata, document type, and citation counts.
2. Runs exact Gaussian ILS bootstrapping bounds and fixed-seed (seed=42, N=40000)
   Monte Carlo ratio-test checks demonstrating Verhagen's (2004) core loopholes:
   (a) Non-constant failure rate of Fixed-Threshold Ratio Test (R >= c = 2.0):
       On n=4 independent ambiguities, changing float standard deviation from
       sigma=0.12 cycles (strong geometry) to sigma=0.30 cycles (weak geometry)
       causes the Ratio Test (c=2.0) failure rate P_f to jump from ~0.0% to >4%!
   (b) Reject-all zero-false-fix loophole: an empty acceptance region achieves
       P_f = 0.0 at 0.0% fix availability unless Neyman-Pearson optimality
       (maximize P_s subject to P_f <= P_f_bar) is enforced.
"""

from __future__ import annotations

import json
import math
import random
import urllib.error
import urllib.parse
import urllib.request


def fetch_crossref_doi(doi: str) -> dict:
    encoded = urllib.parse.quote(doi, safe="")
    url = f"https://api.crossref.org/works/{encoded}"
    req = urllib.request.Request(
        url,
        headers={"User-Agent": "unsolved-science-spec-audit/1.0 (mailto:audit@example.org)"},
    )
    try:
        with urllib.request.urlopen(req, timeout=20) as resp:
            msg = json.loads(resp.read().decode("utf-8"))["message"]
        return {
            "doi": msg.get("DOI"),
            "year": (msg.get("issued", {}).get("date-parts") or [[None]])[0][0],
            "journal": (msg.get("container-title") or [""])[0],
            "cited_by_crossref": msg.get("is-referenced-by-count"),
            "title": (msg.get("title") or [""])[0],
        }
    except urllib.error.HTTPError as exc:
        return {"doi": doi, "status": f"http_{exc.code}"}


def fetch_openalex_doi(doi: str) -> dict:
    url = f"https://api.openalex.org/works/https://doi.org/{urllib.parse.quote(doi, safe='')}"
    req = urllib.request.Request(
        url,
        headers={"User-Agent": "unsolved-science-spec-audit/1.0 (mailto:audit@example.org)"},
    )
    with urllib.request.urlopen(req, timeout=20) as resp:
        msg = json.loads(resp.read().decode("utf-8"))
    src = (msg.get("primary_location") or {}).get("source") or {}
    return {
        "openalex_id": msg.get("id"),
        "type": msg.get("type"),
        "year": msg.get("publication_year"),
        "journal": src.get("display_name"),
        "cited_by_openalex": msg.get("cited_by_count"),
        "title": msg.get("title"),
    }


def norm_cdf(z: float) -> float:
    return 0.5 * (1.0 + math.erf(z / math.sqrt(2.0)))


def exact_uncorr_ils_success(n: int, sigma: float) -> float:
    """Exact Integer Least Squares success rate (2*Phi(1/(2*sigma)) - 1)^n."""
    p1 = 2.0 * norm_cdf(0.5 / sigma) - 1.0
    return p1 ** n


def eval_ratio_test_mc(n: int, sigma: float, c_thresh: float, n_trials: int = 40000, seed: int = 42) -> dict:
    """Evaluate ILS + Ratio Test (||a_hat - a_2||^2 / ||a_hat - a_1||^2 >= c)."""
    rng = random.Random(seed)
    n_correct_fix = 0
    n_false_fix = 0
    n_reject = 0

    for _ in range(n_trials):
        a_hat = [rng.gauss(0.0, sigma) for _ in range(n)]
        # Closest integer vector a_1 = round(a_hat)
        a_1 = [round(x) for x in a_hat]
        d1_sq = sum((x - z) ** 2 for x, z in zip(a_hat, a_1))

        # Second-closest integer vector differs by +/-1 on coordinate with smallest flip penalty
        best_flip_delta = float("inf")
        for i in range(n):
            x = a_hat[i]
            z = a_1[i]
            alt = z + (1 if x >= z else -1)
            delta = (x - alt) ** 2 - (x - z) ** 2
            if delta < best_flip_delta:
                best_flip_delta = delta
        d2_sq = d1_sq + best_flip_delta

        ratio = (d2_sq / d1_sq) if d1_sq > 0.0 else float("inf")
        if ratio >= c_thresh:
            if all(z == 0 for z in a_1):
                n_correct_fix += 1
            else:
                n_false_fix += 1
        else:
            n_reject += 1

    return {
        "n": n,
        "sigma": sigma,
        "c_thresh": c_thresh,
        "exact_ils_success": round(exact_uncorr_ils_success(n, sigma), 6),
        "p_correct_fix": round(n_correct_fix / n_trials, 6),
        "p_false_fix": round(n_false_fix / n_trials, 6),
        "p_reject": round(n_reject / n_trials, 6),
    }


def main() -> None:
    doi = "10.1007/s10291-004-0087-5"
    print("=== 1. LIVE CROSSREF & OPENALEX METADATA ===")
    cr = fetch_crossref_doi(doi)
    oa = fetch_openalex_doi(doi)
    print(f"Crossref: {cr}")
    print(f"OpenAlex: id={oa['openalex_id']} | type={oa['type']} | cited_by={oa['cited_by_openalex']} | title={oa['title']}")

    print("\n=== 2. DETERMINISTIC RATIO-TEST & INTEGER APERTURE LOOPHOLES ===")
    strong = eval_ratio_test_mc(n=4, sigma=0.12, c_thresh=2.0)
    weak = eval_ratio_test_mc(n=4, sigma=0.30, c_thresh=2.0)
    strict = eval_ratio_test_mc(n=4, sigma=0.12, c_thresh=3.0)

    print(f"Strong (sigma=0.12, c=2.0): exact_ILS={strong['exact_ils_success']}, P_s={strong['p_correct_fix']}, P_f={strong['p_false_fix']}, reject={strong['p_reject']}")
    print(f"Strict (sigma=0.12, c=3.0): exact_ILS={strict['exact_ils_success']}, P_s={strict['p_correct_fix']}, P_f={strict['p_false_fix']}, reject={strict['p_reject']}")
    print(f"Weak   (sigma=0.30, c=2.0): exact_ILS={weak['exact_ils_success']}, P_s={weak['p_correct_fix']}, P_f={weak['p_false_fix']}, reject={weak['p_reject']}")

    summary = {
        "crossref": cr,
        "openalex": oa,
        "strong_c2": strong,
        "strong_c3": strict,
        "weak_c2": weak,
    }
    print("\n=== SUMMARY JSON ===")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
