"""Finite exact computation of the binary LCP security parameter d_LCP(n,k).

Problem (ARXC-30140).  For a binary linear complementary pair (C1, C2) with
dim(C1) = k, dim(C2) = n-k and C1 + C2 = F_2^n, the security parameter is

    s(C1, C2) = min{ d(C1), d(C2^perp) },

and d_LCP(n,k) is the largest such s.  The source paper settles existence and
shows d_LCP(n,k) is either d_L(n,k) or d_L(n,k)-1; the residual computable task
is the exact finite value of d_LCP(n,k).

Reduction used here.  Put D = C2^perp.  Then dim(D) = k and C2 = D^perp, so a
pair (C1, C2) is an LCP pair exactly when C1 intersects D^perp trivially.
Writing A for a basis of C1 and B for a basis of D, that condition is

    the k x k GF(2) Gram matrix G(A,B), G_ij = <a_i, b_j> mod 2, is invertible.

Conversely every pair of k-dimensional subspaces (A, D) with invertible Gram
matrix yields the LCP pair (A, D^perp).  Therefore

    d_LCP(n,k) = max { min(d(A), d(D)) : A, D <= F_2^n, dim = k,
                       Gram(A, D) invertible }.

This halves the enumeration dimension: both operands are k-dimensional, and
the search only runs over the candidate threshold d_L(n,k), d_L(n,k)-1, ...

An independent direct routine enumerates C2 itself, computes d(C2^perp) from
the dual code, and tests complementarity with rank(A + C2) = n.  The two
routines agree on every (n,k) with n <= 6, which validates the reduction.

Run from anywhere:

    python -X utf8 artifacts/0jz-arxc-30140-lcp-reduction.py
"""

from __future__ import annotations

import itertools
import json
from pathlib import Path

MAX_N = 8
REPORT_NAME = "0jz-arxc-30140-lcp-report.json"
DIRECT_MAX_N = 6


def rank_gf2(rows: list[int]) -> int:
    """Rank of a list of bit-mask vectors over GF(2)."""
    basis: list[int] = []
    for value in rows:
        y = value
        for b in basis:
            y = min(y, y ^ b)
        if y:
            basis.append(y)
            basis.sort(reverse=True)
    return len(basis)


def subspaces(n: int, k: int):
    """Yield every k-dimensional subspace of F_2^n exactly once, in RREF."""
    for pivots in itertools.combinations(range(n), k):
        available = [[c for c in range(p + 1, n) if c not in pivots] for p in pivots]
        width = sum(len(cols) for cols in available)
        for bits in range(1 << width):
            rows = []
            offset = 0
            for p, cols in zip(pivots, available):
                row = 1 << p
                for c in cols:
                    if bits & (1 << offset):
                        row |= 1 << c
                    offset += 1
                rows.append(row)
            yield rows


def codewords(rows: list[int]) -> list[int]:
    words = [0]
    for row in rows:
        words += [w ^ row for w in words]
    return words


def min_distance(rows: list[int]) -> int:
    return min((w.bit_count() for w in codewords(rows) if w), default=0)


def rref(rows: list[int], n: int) -> tuple[list[int], list[int]]:
    """Reduced row echelon form and its pivot columns over GF(2)."""
    mat = list(rows)
    pivot_cols: list[int] = []
    r = 0
    for c in range(n):
        pivot = next((i for i in range(r, len(mat)) if (mat[i] >> c) & 1), None)
        if pivot is None:
            continue
        mat[r], mat[pivot] = mat[pivot], mat[r]
        for i in range(len(mat)):
            if i != r and (mat[i] >> c) & 1:
                mat[i] ^= mat[r]
        pivot_cols.append(c)
        r += 1
        if r == len(mat):
            break
    return mat[:r], pivot_cols


def dual_rows(rows: list[int], n: int) -> list[int]:
    """A basis of the orthogonal complement of span(rows), via RREF nullspace."""
    reduced, pivot_cols = rref(rows, n)
    result: list[int] = []
    for c in range(n):
        if c in pivot_cols:
            continue
        vec = 1 << c
        for row, pc in zip(reduced, pivot_cols):
            if (row & vec).bit_count() & 1:
                vec |= 1 << pc
        result.append(vec)
    return result


def gram_rows(a: list[int], b: list[int]) -> list[int]:
    return [
        sum(((x & y).bit_count() & 1) << j for j, y in enumerate(b))
        for x in a
    ]


def invertible_gram(a: list[int], b: list[int], k: int) -> bool:
    return rank_gf2(gram_rows(a, b)) == k


def gaussian_binomial(n: int, k: int) -> int:
    num = 1
    den = 1
    for i in range(k):
        num *= 2 ** n - 2 ** i
        den *= 2 ** k - 2 ** i
    return num // den


def paired_search(n: int, k: int, subs: list[tuple[list[int], int]], d_l: int):
    """Search over pairs (A, D) of k-subspaces with invertible Gram matrix."""
    best = -1
    witness = None
    examined = 0
    for s in range(d_l, 0, -1):
        candidates = [rows for rows, dist in subs if dist >= s]
        for a in candidates:
            for b in candidates:
                examined += 1
                if invertible_gram(a, b, k):
                    best, witness = s, (a, b)
                    return best, witness, examined
    return best, witness, examined


def direct_search(n: int, k: int, subs_k, subs_nk, d_l: int):
    """Independent enumeration of C2 and its dual; no Gram-matrix reduction."""
    dual_info = []
    for rows in subs_nk:
        d_dual = min_distance(dual_rows(rows, n))
        if d_dual > 0:
            dual_info.append((rows, d_dual))
    for s in range(d_l, 0, -1):
        left = [rows for rows, dist in subs_k if dist >= s]
        right = [rows for rows, d in dual_info if d >= s]
        for a in left:
            for c2 in right:
                if rank_gf2(a + c2) == n:  # C1 intersects C2 trivially
                    return s
    return -1


def masks(rows: list[int], n: int) -> list[str]:
    return [format(r, f"0{n}b") for r in rows]


def solve_case(n: int, k: int, do_direct: bool) -> dict:
    subs = [(rows, min_distance(rows)) for rows in subspaces(n, k)]
    d_l = max(d for _, d in subs)
    d_lcp, witness, examined = paired_search(n, k, subs, d_l)

    a, b = witness
    gram_full = invertible_gram(a, b, k)
    d_a, d_b = min_distance(a), min_distance(b)
    record = {
        "n": n,
        "k": k,
        "num_k_subspaces": len(subs),
        "gaussian_binomial": gaussian_binomial(n, k),
        "d_L": d_l,
        "d_LCP": d_lcp,
        "gap": d_l - d_lcp,
        "pair_checks_to_witness": examined,
        "candidates_at_d_L": sum(d >= d_l for _, d in subs),
        "candidates_at_d_L_minus_1": sum(d >= d_l - 1 for _, d in subs),
        "witness_basis_C1": masks(a, n),
        "witness_basis_D": masks(b, n),
        "witness_d_C1": d_a,
        "witness_d_D": d_b,
        "witness_gram_invertible": gram_full,
        "witness_security": min(d_a, d_b),
    }
    if do_direct:
        subs_nk = list(subspaces(n, n - k))
        record["direct_d_LCP"] = direct_search(n, k, subs, subs_nk, d_l)
    return record


def build_report() -> dict:
    cases = []
    for n in range(2, MAX_N + 1):
        for k in range(1, n // 2 + 1):
            cases.append(solve_case(n, k, do_direct=n <= DIRECT_MAX_N))

    self_tests = {
        "subspace_counts_are_gaussian_binomials": all(
            c["num_k_subspaces"] == c["gaussian_binomial"] for c in cases
        ),
        "witness_gram_invertible": all(c["witness_gram_invertible"] for c in cases),
        "witness_security_matches_d_LCP": all(
            c["witness_security"] == c["d_LCP"] for c in cases
        ),
        "witness_distances_reach_threshold": all(
            c["witness_d_C1"] >= c["d_LCP"] and c["witness_d_D"] >= c["d_LCP"]
            for c in cases
        ),
        "gap_is_zero_or_one": all(c["gap"] in (0, 1) for c in cases),
        "k1_parity_rule": all(
            c["d_LCP"] == (c["n"] if c["n"] % 2 else c["n"] - 1)
            for c in cases if c["k"] == 1
        ),
        "direct_cross_check_n_le_6": all(
            c["direct_d_LCP"] == c["d_LCP"] for c in cases if "direct_d_LCP" in c
        ),
        "values_match_reference_enumeration": all(
            c["d_LCP"] == expected
            for c, expected in zip(cases, [1, 3, 3, 2, 5, 3, 5, 4, 3, 7, 4, 4, 7, 5, 4, 3])
        ),
        "eight_four_upper_bound_not_attained": (
            next(c for c in cases if c["n"] == 8 and c["k"] == 4)["gap"] == 1
            and next(c for c in cases if c["n"] == 8 and c["k"] == 4)["candidates_at_d_L"] == 30
            and next(c for c in cases if c["n"] == 8 and c["k"] == 4)["pair_checks_to_witness"] > 30 * 30
        ),
    }
    if not all(self_tests.values()):
        raise SystemExit(f"self-test failure: {self_tests}")

    return {
        "problem_id": "ARXC-30140",
        "title": "An open problem and a conjecture on binary linear complementary pairs of codes",
        "contribution": "exact finite computation of the residual security parameter d_LCP(n,k) for n=2..8",
        "status_scope": "finite exact milestones; no general-n theorem claimed",
        "method": {
            "reduction": "With D = C2^perp the LCP condition is C1 intersects D^perp trivially, equivalent to invertibility of the k x k GF(2) Gram matrix of bases of C1 and D. Thus d_LCP(n,k) is the largest s such that two k-dimensional subspaces with minimum distance at least s have invertible Gram matrix.",
            "threshold_search": "Test s = d_L(n,k), d_L(n,k)-1, ... until a witness is found; d_L(n,k) is an upper bound because both C1 and D are k-dimensional.",
            "independent_check": "For n <= 6, enumerate C2 directly, compute d(C2^perp) from the dual code, test rank(C1 + C2) = n, and require the same d_LCP.",
            "subspace_enumeration": "Canonical RREF: each k-dimensional subspace of F_2^n appears exactly once; counts equal Gaussian binomials.",
        },
        "dependencies": {},
        "max_n": MAX_N,
        "direct_cross_check_max_n": DIRECT_MAX_N,
        "cases": cases,
        "self_tests": self_tests,
        "interpretation": {
            "paper_context": "The source paper settles existence of binary LCPs and proves d_LCP(n,k) is d_L(n,k) or d_L(n,k)-1. This artifact computes which case holds for every (n,k) with n <= 8.",
            "k1_rule": "For k=1 the computed value is the largest odd integer <= n: n when n is odd, n-1 when n is even.",
            "not_attained": "At (n,k)=(8,4) the computed d_LCP is 3 while d_L is 4, an explicit finite witness that the upper bound is not always attained.",
            "milestones": "These are machine-recomputable finite values, not a general-n solution.",
        },
    }


def main() -> None:
    report = build_report()
    target = Path(__file__).with_name(REPORT_NAME)
    target.write_text(
        json.dumps(report, ensure_ascii=False, indent=2, sort_keys=True) + "\n",
        encoding="utf-8",
    )
    print(
        json.dumps(
            {
                "report": str(target),
                "cases": len(report["cases"]),
                "values": [[c["n"], c["k"], c["d_L"], c["d_LCP"]] for c in report["cases"]],
                "self_tests": report["self_tests"],
            },
            ensure_ascii=False,
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
