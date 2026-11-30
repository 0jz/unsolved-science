#!/usr/bin/env python3
"""Reproducible specification & Diophantine-obstruction audit for CS-10016.

Zero external dependencies (Python 3.12 stdlib only).
Checks repository verifier state & noun-phrase stub statement, verifies quadratic
Hasse-Minkowski local-global witnesses vs. Selmer's degree-3 Hasse-principle
counterexample (3x^3 + 4y^3 + 5z^3 = 0, smooth mod p yet zero small Q-points),
and queries Crossref live for Koenigsmann (2016).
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
    entry = next(p for p in probs if p.get("id") == "CS-10016")
    verifier_rel = entry["verification"]["verifier_repo"]
    stmt = entry["statement"]
    return {
        "problem_id": entry["id"],
        "title": entry["title"],
        "statement": stmt,
        "statement_is_noun_phrase_stub": (not stmt.strip().endswith("?") and "decide" not in stmt.lower()),
        "tier": entry["verification"]["tier"],
        "adapter": entry["verification"]["adapter"],
        "verifier_repo": verifier_rel,
        "verifier_exists": (REPO_ROOT / verifier_rel).exists(),
        "source_count": len(entry.get("sources", [])),
    }


def hasse_minkowski_degree2_witnesses() -> dict:
    """Compare x^2 + y^2 - 3z^2 = 0 (no Q3/Q solution) vs x^2 + y^2 - 5z^2 = 0 ((1,2,1))."""
    # Check x^2 + y^2 == 3*z^2 mod 3: only (0,0) works when z != 0 mod 3 -> infinite descent!
    # Specifically, if 3 nmid z, 3*z^2 === 0 mod 3, while x^2+y^2 === 0 mod 3 requires x===y===0 mod 3,
    # forcing 9 | 3z^2 => 3 | z, contradiction. Check all (x, y) in F_3^2 with not both 0:
    non_zero_mod3_hits = sum(
        1 for x in range(3) for y in range(3) if (x, y) != (0, 0) and (x * x + y * y) % 3 == 0
    )
    sol_5 = (1, 2, 1)
    sol_5_ok = (sol_5[0] ** 2 + sol_5[1] ** 2 - 5 * (sol_5[2] ** 2)) == 0
    return {
        "ternary_3_nonzero_mod3_pairs": non_zero_mod3_hits,
        "ternary_5_rational_solution": list(sol_5),
        "ternary_5_verified": sol_5_ok,
    }


def selmer_cubic_audit(height_bound: int = 40) -> dict:
    """Verify Selmer's cubic 3x^3 + 4y^3 + 5z^3 = 0 has smooth mod-p roots yet 0 bounded Q-points."""
    # Check smooth (non-singular, at least one partial derivative != 0 mod p) roots mod p
    # Wait: for p in {2, 3, 5, 7, 11, 13}, check primitive triple (x,y,z) mod p with
    # 3x^3 + 4y^3 + 5z^3 === 0 (mod p) and (9x^2, 12y^2, 15z^2) != (0,0,0) mod p (Hensel liftable!).
    primes = [2, 3, 5, 7, 11, 13, 17, 19]
    smooth_local_witnesses: dict[int, list[int]] = {}
    for p in primes:
        if p == 3:
            # At bad prime p=3, v_3(grad f) = 1 when 3 nmid y or z; generalized Hensel needs v_3(f) >= 3 (mod 27)
            found = None
            for y in range(27):
                if y % 3 == 0:
                    continue
                for z in range(27):
                    val = 4 * y**3 + 5 * z**3
                    if val % 27 == 0:
                        found = [0, y, z]
                        break
                if found:
                    break
            smooth_local_witnesses[3] = found if found is not None else []
            continue
        found = None
        for x in range(p):
            for y in range(p):
                for z in range(p):
                    if (x, y, z) == (0, 0, 0):
                        continue
                    if (3 * x**3 + 4 * y**3 + 5 * z**3) % p == 0:
                        if ((9 * x * x) % p != 0) or ((12 * y * y) % p != 0) or ((15 * z * z) % p != 0):
                            found = [x, y, z]
                            break
                if found:
                    break
            if found:
                break
        smooth_local_witnesses[p] = found if found is not None else []

    # Exhaustive primitive integer check |x|, |y|, |z| <= height_bound using cube lookup
    cubes_3: dict[int, list[int]] = {}
    cubes_4: dict[int, list[int]] = {}
    for v in range(-height_bound, height_bound + 1):
        c = v**3
        cubes_3.setdefault(3 * c, []).append(v)
        cubes_4.setdefault(4 * c, []).append(v)

    # Check 3x^3 + 4y^3 = -5z^3 for primitive non-zero triples:
    sum_34: dict[int, tuple[int, int]] = {}
    for x in range(-height_bound, height_bound + 1):
        cx = 3 * (x**3)
        for y in range(-height_bound, height_bound + 1):
            sum_34[cx + 4 * (y**3)] = (x, y)

    q_hits = 0
    for z in range(1, height_bound + 1):
        rhs = -5 * (z**3)
        if rhs in sum_34:
            x, y = sum_34[rhs]
            if (x, y, z) != (0, 0, 0):
                q_hits += 1

    return {
        "equation": "3x^3 + 4y^3 + 5z^3 = 0",
        "smooth_hensel_witness_by_prime": smooth_local_witnesses,
        "all_tested_primes_hensel_smooth": all(bool(v) for v in smooth_local_witnesses.values()),
        "height_bound": height_bound,
        "bounded_nonzero_rational_hits": q_hits,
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
        "degree2_hasse_minkowski": hasse_minkowski_degree2_witnesses(),
        "degree3_selmer_counterexample": selmer_cubic_audit(height_bound=40),
        "crossref_literature": fetch_crossref(
            [
                "10.4007/annals.2016.183.1.2",  # Koenigsmann 2016 (Defining Z in Q)
            ]
        ),
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
