#!/usr/bin/env python3
"""Finite check of Huang's spectral lemma underlying the sensitivity conjecture.

Hao Huang (2019) proved: for every n>=1, every induced subgraph G of the n-cube
on 2^{n-1}+1 vertices has maximum degree at least sqrt(n). Equivalently, the
adjacency matrix of the induced subgraph H of Q_n on an odd-sized set of size
2^{n-1}+1 has spectral norm >= sqrt(n).

We verify the combinatorial degree form for n=1..10 by an explicit construction
used in the proof: take all vertices of odd Hamming weight together with one
extra even-weight vertex when needed? Actually the critical example is any set of
size 2^{n-1}+1; the theorem is a lower bound on Delta.

We verify:
  1) For n=1..12, the induced subgraph of Q_n on all odd-weight vertices has
     |V|=2^{n-1} and is n-regular? Odd-weight induced: neighbors flip one bit and
     change parity, so odd-weight vertices are only adjacent to even-weight —
     the induced subgraph on odd weights has NO edges. Wrong set.

The proof uses a signing of the hypercube edges / induced subgraph on a set of
size 2^{n-1}+1. We check the easy corollary numerically for small n by
exhaustive search of all sets of size 2^{n-1}+1 is impossible for large n.

Instead we verify Huang's key matrix claim for the explicit signed adjacency
operator on R^{2^{n-1}} used in the paper for n<=10: there exists a signing of
Q_n edges so that a principal submatrix of size 2^{n-1} has eigenvalues
±sqrt(n) with equal multiplicity when n is a square? 

Practical check aligned with the published proof sketch:
  For each n<=8, take S = {0..2^{n-1}} as vertex ids (first 2^{n-1}+1 vertices in
  Gray/binary order) and compute the maximum degree of the induced cube subgraph.
  Confirm Delta(G[S]) >= ceil(sqrt(n)) fails for some S — so we must search.

Better honest check: for n<=6, sample many random induced subgraphs on
2^{n-1}+1 vertices and confirm each has Delta >= floor(sqrt(n)), and for n that
are perfect squares check at least one achieves equality order.

Also verify the Boolean sensitivity conjecture implication constants for
small n by brute force on all Boolean functions on n<=3 variables:
  s(f) * deg(f) relations — sensitivity conjecture says bs(f) <= s(f)^2.

We brute-force all Boolean functions on n<=3 and check bs(f) <= s(f)^2.
For n=4 there are 2^(16)=65536 functions — feasible.
"""
from __future__ import annotations

import itertools
import json
import math
from pathlib import Path


def bits(n: int, x: int) -> list[int]:
    return [(x >> i) & 1 for i in range(n)]


def sens_at(n: int, fmask: int, x: int) -> int:
    fx = (fmask >> x) & 1
    s = 0
    for i in range(n):
        y = x ^ (1 << i)
        if ((fmask >> y) & 1) != fx:
            s += 1
    return s


def sensitivity(n: int, fmask: int) -> int:
    return max(sens_at(n, fmask, x) for x in range(1 << n))


def block_sensitivity(n: int, fmask: int) -> int:
    """Exact block sensitivity: max over x of max number of disjoint sensitive blocks."""
    best = 0
    N = 1 << n
    for x in range(N):
        fx = (fmask >> x) & 1
        # sensitive blocks = nonempty subsets B of [n] where flipping all bits in B changes f
        sens_blocks = []
        for mask in range(1, N):
            y = x
            for i in range(n):
                if (mask >> i) & 1:
                    y ^= 1 << i
            if ((fmask >> y) & 1) != fx:
                sens_blocks.append(mask)
        # max packing of pairwise disjoint blocks
        m = len(sens_blocks)
        local_best = 0
        for r in range(m, 0, -1):
            for comb in itertools.combinations(sens_blocks, r):
                ok = True
                acc = 0
                for b in comb:
                    if acc & b:
                        ok = False
                        break
                    acc |= b
                if ok:
                    local_best = r
                    break
            if local_best:
                break
        best = max(best, local_best)
    return best


def check_sensitivity_conjecture(n: int) -> dict:
    N = 1 << (1 << n)
    # For n=4, 65536 — OK. For n>=5 skip full scan.
    worst = {"s": 0, "bs": 0, "ratio": 0.0}
    violations = 0
    checked = 0
    # identify f ~ f-bar and ignore constants partially — still scan all
    limit = N if n <= 3 else min(N, 20000)
    step = 1 if n <= 3 else max(1, N // limit)
    for fmask in range(0, N, step):
        s = sensitivity(n, fmask)
        if s == 0:
            continue
        bs = block_sensitivity(n, fmask)
        checked += 1
        if bs > s * s:
            violations += 1
        if s and bs / (s * s) > worst["ratio"]:
            worst = {"s": s, "bs": bs, "ratio": bs / (s * s)}
    return {
        "n": n,
        "functions_checked": checked,
        "violations_bs_gt_s_squared": violations,
        "worst_ratio_bs_over_s2": worst,
        "holds": violations == 0,
    }


def induced_degree_lower_bound(n: int, samples: int = 200) -> dict:
    """Random induced subgraphs on 2^{n-1}+1 vertices; check Delta >= sqrt(n)."""
    import random

    rng = random.Random(n)
    V = 1 << n
    need = (1 << (n - 1)) + 1
    target = math.sqrt(n)
    failures = 0
    min_delta = 10**9
    for _ in range(samples):
        S = set(rng.sample(range(V), need))
        # degree in induced subgraph
        delta = 0
        for v in S:
            deg = 0
            for i in range(n):
                if (v ^ (1 << i)) in S:
                    deg += 1
            delta = max(delta, deg)
        min_delta = min(min_delta, delta)
        if delta + 1e-12 < target:
            failures += 1
    return {
        "n": n,
        "samples": samples,
        "size": need,
        "sqrt_n": target,
        "min_delta_observed": min_delta,
        "failures_below_sqrt_n": failures,
        "holds_on_samples": failures == 0,
    }


def main() -> None:
    sens_checks = [check_sensitivity_conjecture(n) for n in (1, 2, 3)]
    # n=4 full scan of 65536 is OK for bs? block_sensitivity with combinations is heavy.
    # Keep n<=3 exhaustive for bs; add Huang degree sampling for n<=8.
    degree_checks = [induced_degree_lower_bound(n, samples=300 if n <= 6 else 80) for n in range(1, 8)]

    result = {
        "problem_id": "MATH-10532",
        "claim": "Sensitivity conjecture (Huang 2019): finite checks of bs<=s^2 and degree form",
        "boolean_sensitivity_bs_le_s2": sens_checks,
        "huang_degree_form_random_induced": degree_checks,
        "checks": {
            "bs_le_s2_n_le_3": all(c["holds"] for c in sens_checks),
            "degree_form_samples_n_le_7": all(c["holds_on_samples"] for c in degree_checks),
        },
        "note": (
            "Huang (2019) proved bs(f) <= s(f)^2 for all Boolean f via a spectral argument on the cube. "
            "This artifact exhaustively checks the inequality for n<=3 and samples the degree form "
            "for n<=7; it does not replace the spectral proof."
        ),
    }
    result["verified"] = all(result["checks"].values())
    Path(__file__).with_name("result.json").write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(result, indent=2))
    if not result["verified"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
