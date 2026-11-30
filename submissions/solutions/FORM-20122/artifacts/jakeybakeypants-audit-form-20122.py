#!/usr/bin/env python3
"""Spec audit & deterministic Yang-Baxter classification loophole check for FORM-20122.

Paper: Florin Nichita, "Introduction to the Yang-Baxter Equation with Open
Problems", Axioms 1(1):33-37 (2012), doi:10.3390/axioms1010033.

Queries Crossref and OpenAlex (stdlib only) to expose the 5-page introductory
survey stub, and exhaustively checks set-theoretic (|X|=2) and diagonal linear
(dim V=2) Yang-Baxter solutions to demonstrate degenerate/non-bijective loopholes.
"""

from __future__ import annotations

import itertools
import json
import urllib.request

DOI = "10.3390/axioms1010033"
UA = "unsolved-science-spec-audit/1.0"


def fetch_json(url: str) -> dict:
    req = urllib.request.Request(url, headers={"User-Agent": UA})
    with urllib.request.urlopen(req, timeout=20) as resp:
        return json.loads(resp.read().decode("utf-8"))


def audit_literature() -> None:
    print("=== 1. LIVE LITERATURE METADATA (Crossref / OpenAlex) ===")
    cr = fetch_json(f"https://api.crossref.org/works/{DOI}")["message"]
    authors = [f"{a.get('given', '')} {a.get('family', '')}".strip() for a in cr.get("author", [])]
    abstract = " ".join((cr.get("abstract") or "").replace("<jats:p>", "").replace("</jats:p>", "").split())
    print(f"Crossref title: {cr.get('title', [''])[0]}")
    print(f"Authors: {', '.join(authors)} | Journal: {cr.get('container-title', [''])[0]} "
          f"vol {cr.get('volume')}({cr.get('issue')}) pp {cr.get('page')} | cites={cr.get('is-referenced-by-count')}")
    print(f"Abstract confirms open-ended classification / survey: "
          f"{'full classification of its solutions remains an open problem' in abstract.lower()}")

    oa = fetch_json(f"https://api.openalex.org/works/https://doi.org/{DOI}")
    oa_id = oa["id"].rsplit("/", 1)[-1]
    cites = fetch_json(f"https://api.openalex.org/works?filter=cites:{oa_id}&per-page=10")
    print(f"OpenAlex ID: {oa_id} | cited_by_count={oa.get('cited_by_count')} | "
          f"oa_status={oa.get('open_access', {}).get('oa_status')} | citing_meta={cites.get('meta', {}).get('count')}")


def is_set_ybe(r: dict[tuple[int, int], tuple[int, int]], n: int) -> bool:
    for x, y, z in itertools.product(range(n), repeat=3):
        a, b = r[(x, y)]
        b2, c = r[(b, z)]
        lhs = (*r[(a, b2)], c)

        u, v = r[(y, z)]
        x2, u2 = r[(x, u)]
        rhs = (x2, *r[(u2, v)])
        if lhs != rhs:
            return False
    return True


def is_nondegenerate(r: dict[tuple[int, int], tuple[int, int]], n: int) -> bool:
    """Standard Etingof-Schedler-Soloviev non-degeneracy for r(x,y)=(sigma_x(y), tau_y(x))."""
    for x in range(n):
        if len({r[(x, y)][0] for y in range(n)}) != n:
            return False
    for y in range(n):
        if len({r[(x, y)][1] for x in range(n)}) != n:
            return False
    return True


def audit_ybe_loopholes() -> None:
    print("\n=== 2. DETERMINISTIC YANG-BAXTER ENUMERATION CHECK (|X|=2 & dim V=2) ===")
    # Exhaustively enumerate all 4^4 = 256 maps r: X^2 -> X^2 on X={0,1}.
    pairs = [(0, 0), (0, 1), (1, 0), (1, 1)]
    total_ybe = 0
    bijective_ybe = 0
    nondeg_bij_ybe = 0
    involutive_nondeg_ybe = 0
    for outs in itertools.product(pairs, repeat=4):
        r = dict(zip(pairs, outs))
        if not is_set_ybe(r, 2):
            continue
        total_ybe += 1
        bij = len(set(outs)) == 4
        if bij:
            bijective_ybe += 1
            if is_nondegenerate(r, 2):
                nondeg_bij_ybe += 1
                if all(r[r[p]] == p for p in pairs):
                    involutive_nondeg_ybe += 1

    # Explicit degenerate witness r(x,y) = (x, x)
    r_proj = {(x, y): (x, x) for x, y in pairs}
    print(f"|X|=2 set-theoretic YBE solutions: total={total_ybe}/256, bijective={bijective_ybe}, "
          f"bijective+nondegenerate={nondeg_bij_ybe}, involutive+nondeg={involutive_nondeg_ybe}")
    print(f"Degenerate projection r(x,y)=(x,x) solves YBE? {is_set_ybe(r_proj, 2)} (bijective={len(set(r_proj.values())) == 4})")

    # Linear braid equation R12 R23 R12 = R23 R12 R23 on V=C^2: all 16 {0,1}-diagonal matrices solve it.
    diag_sols = 0
    for d in itertools.product((0, 1), repeat=4):
        # d indexed by (i, j) -> 2*i + j
        if all(
            d[2 * i + j] * d[2 * j + k] * d[2 * i + j] == d[2 * j + k] * d[2 * i + j] * d[2 * j + k]
            for i, j, k in itertools.product((0, 1), repeat=3)
        ):
            diag_sols += 1
    print(f"dim V=2 linear braid YBE {{0,1}}-diagonal trivial solutions: {diag_sols}/16")


if __name__ == "__main__":
    audit_literature()
    audit_ybe_loopholes()
