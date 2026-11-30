#!/usr/bin/env python3
"""Reproducible specification & LRS-decidability audit for CS-10015 (Skolem problem).

Zero external dependencies (Python 3.12 stdlib only).
Checks repository verifier state, computes exact integer linear recurrence
trajectories (Berstel's sporadic-zero sequence with zero at n=52 and an order-5
equal-modulus complex-conjugate LRS at the Baker d=5 barrier), and queries Crossref live.
"""

from __future__ import annotations

import json
import math
import urllib.parse
import urllib.request
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[4]
USER_AGENT = "unsolved-science-spec-audit/1.0 (mailto:audit@unsolvedscience.org)"


def check_repo_state() -> dict:
    shard_path = REPO_ROOT / "web" / "data" / "shards" / "formal-sciences.json"
    data = json.loads(shard_path.read_text(encoding="utf-8"))
    probs = data if isinstance(data, list) else data.get("problems", [])
    entry = next(p for p in probs if p.get("id") == "CS-10015")
    verifier_rel = entry["verification"]["verifier_repo"]
    return {
        "problem_id": entry["id"],
        "title": entry["title"],
        "statement": entry["statement"],
        "tier": entry["verification"]["tier"],
        "adapter": entry["verification"]["adapter"],
        "verifier_repo": verifier_rel,
        "verifier_exists": (REPO_ROOT / verifier_rel).exists(),
        "source_count": len(entry.get("sources", [])),
    }


def eval_lrs(coeffs: list[int], init: list[int], length: int) -> list[int]:
    """Evaluate u_{n+d} = sum_{k=0}^{d-1} coeffs[k] * u_{n+k} exactly in Python int."""
    d = len(coeffs)
    seq = list(init)
    while len(seq) < length:
        nxt = sum(coeffs[k] * seq[-d + k] for k in range(d))
        seq.append(nxt)
    return seq


def lrs_witnesses() -> dict:
    # 1. Berstel's order-3 sequence: u_{n+3} = 2*u_{n+2} - 4*u_{n+1} + 4*u_n, init [0, 0, 1]
    #    Wait: let's check both u_{n+3} = 2*u_{n+2} - 4*u_{n+1} + 4*u_n and its exact zeros!
    #    Characteristic poly x^3 - 2x^2 + 4x - 4 has roots ~1.1746 (real) and ~0.4127 +/- 1.797i (|z|~1.845).
    berstel = eval_lrs(coeffs=[4, -4, 2], init=[0, 0, 1], length=120)
    berstel_zeros = [n for n, val in enumerate(berstel) if val == 0]

    # 2. Order-5 integer LRS with 5 roots on circle |z| = 5 (Baker's theorem barrier d >= 5):
    #    Poly P(x) = (x^2 - 6x + 25)(x^2 - 8x + 25)(x - 5)
    #    Expand (x^2 - 6x + 25)(x^2 - 8x + 25) = x^4 - 14x^3 + 98x^2 - 350x + 625
    #    Multiply by (x - 5):
    #    x^5 - 19x^4 + 168x^3 - 840x^2 + 2375x - 3125
    #    Recurrence: u_{n+5} = 19*u_{n+4} - 168*u_{n+3} + 840*u_{n+2} - 2375*u_{n+1} + 3125*u_n
    #    Exact closed form u_n = Re((3+4i)^n) + Re((4+3i)^n) - 2*5^n has roots on |z|=5:
    #    n=0: 1 + 1 - 2 = 0!
    #    Let's compute init values n=0..4 from exact Gaussian integers:
    z1, z2 = complex(3, 4), complex(4, 3)
    # Exact Gaussian integer powers using integer arithmetic:
    def pow_gauss(re: int, im: int, n: int) -> tuple[int, int]:
        ar, ai = 1, 0
        for _ in range(n):
            ar, ai = ar * re - ai * im, ar * im + ai * re
        return ar, ai

    init_d5 = [
        pow_gauss(3, 4, n)[0] + pow_gauss(4, 3, n)[0] - 2 * (5**n)
        for n in range(5)
    ]
    d5_coeffs = [3125, -2375, 840, -168, 19]
    d5_seq = eval_lrs(coeffs=d5_coeffs, init=init_d5, length=80)
    d5_zeros = [n for n, val in enumerate(d5_seq) if val == 0]
    # Also test shifted sequence with u_0 != 0 (init +1*5^n vs -2*5^n -> non-trivial Diophantine cancellation):
    init_d5_shift = [
        pow_gauss(3, 4, n)[0] + pow_gauss(4, 3, n)[0] - (5**n)
        for n in range(5)
    ]
    d5_shift_seq = eval_lrs(coeffs=d5_coeffs, init=init_d5_shift, length=80)
    d5_shift_zeros = [n for n, val in enumerate(d5_shift_seq) if val == 0]
    # Count sign changes in shifted sequence (proving near-zero crossings without hitting 0 in n<80):
    sign_changes = sum(
        1
        for i in range(len(d5_shift_seq) - 1)
        if (d5_shift_seq[i] < 0 < d5_shift_seq[i + 1]) or (d5_shift_seq[i] > 0 > d5_shift_seq[i + 1])
    )

    return {
        "berstel_order": 3,
        "berstel_zeros_up_to_120": berstel_zeros,
        "berstel_u52": berstel[52] if len(berstel) > 52 else None,
        "order5_equal_modulus_circle_radius": 5,
        "order5_init": init_d5,
        "order5_zeros_up_to_80": d5_zeros,
        "order5_shifted_init": init_d5_shift,
        "order5_shifted_zeros_up_to_80": d5_shift_zeros,
        "order5_shifted_sign_changes_up_to_80": sign_changes,
        "z1_angle_rad": round(math.atan2(4, 3), 6),
        "z2_angle_rad": round(math.atan2(3, 4), 6),
    }


def fetch_crossref(dois: list[str]) -> list[dict]:
    results = []
    for doi in dois:
        url = f"https://api.crossref.org/works/{urllib.parse.quote(doi, safe='')}"
        req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
        try:
            with urllib.request.urlopen(req, timeout=15) as resp:
                msg = json.loads(resp.read().decode("utf-8"))["message"]
            title = " ".join((msg.get("title") or [""])[0].split())
            year = (
                msg.get("published-print", {}).get("date-parts", [[None]])[0][0]
                or msg.get("published-online", {}).get("date-parts", [[None]])[0][0]
            )
            results.append(
                {
                    "doi": doi,
                    "status": "ok",
                    "title": title,
                    "year": year,
                    "is_referenced_by_count": msg.get("is-referenced-by-count"),
                }
            )
        except Exception as exc:
            results.append({"doi": doi, "status": f"error: {exc}"})
    return results


def main() -> None:
    report = {
        "repo_check": check_repo_state(),
        "lrs_witnesses": lrs_witnesses(),
        "crossref_literature": fetch_crossref(
            [
                "10.1007/978-3-642-33512-9_3",  # Ouaknine & Worrell 2012 (Decision Problems for LRS)
            ]
        ),
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
