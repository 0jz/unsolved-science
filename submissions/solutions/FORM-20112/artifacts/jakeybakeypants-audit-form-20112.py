#!/usr/bin/env python3
"""Spec audit & deterministic Gronwall/Picard loophole checks for FORM-20112.

Paper: Ioan A. Rus, "Gronwall Lemmas: Ten Open Problems", Scientiae
Mathematicae Japonicae Online, e-2009, No. 2 (2009) 221-228 (OpenAlex W358593517).

Queries OpenAlex and JAMS (stdlib only) to document the mangled author metadata,
10-problem survey umbrella (including open-ended Problems 9-10), and verifies
exact rational/numerical witnesses for Problem 1 monotonicity and Problem 5/8
bound tightness.
"""

from __future__ import annotations

import json
import math
import urllib.request
from fractions import Fraction

OA_ID = "W358593517"
PDF_URL = "http://www.jams.or.jp/scm/contents/e-2009-3/2009-29.pdf"
UA = "unsolved-science-spec-audit/1.0"


def fetch_json(url: str) -> dict:
    req = urllib.request.Request(url, headers={"User-Agent": UA})
    with urllib.request.urlopen(req, timeout=20) as resp:
        return json.loads(resp.read().decode("utf-8"))


def audit_literature() -> None:
    print("=== 1. LIVE LITERATURE METADATA (OpenAlex / JAMS) ===")
    oa = fetch_json(f"https://api.openalex.org/works/{OA_ID}")
    oa_authors = [a.get("author", {}).get("display_name") for a in oa.get("authorships", [])]
    cites = fetch_json(f"https://api.openalex.org/works?filter=cites:{OA_ID}&per-page=10")
    inv = oa.get("abstract_inverted_index") or {}
    words = {p: w for w, pos in inv.items() for p in pos}
    abstract = " ".join(words[k] for k in sorted(words))
    print(f"OpenAlex ID: {OA_ID} | Title: {oa.get('title')} ({oa.get('publication_year')})")
    print(f"OpenAlex authors (mangled): {oa_authors} | DOI: {oa.get('doi')} | "
          f"oa_status={oa.get('open_access', {}).get('oa_status')}")
    print(f"Cited by: {oa.get('cited_by_count')} (citing_works_meta={cites.get('meta', {}).get('count')})")
    print(f"Abstract confirms 10 research problems: {'ten research problems' in abstract.lower()}")

    req = urllib.request.Request(PDF_URL, headers={"User-Agent": "Mozilla/5.0"})
    with urllib.request.urlopen(req, timeout=15) as resp:
        data = resp.read()
    print(f"JAMS PDF HTTP {resp.status} | bytes={len(data)} | valid_pdf={data[:5] == b'%PDF-'}")


def audit_gronwall_loopholes() -> None:
    print("\n=== 2. DETERMINISTIC PICARD & GRONWALL-BOUND LOOPHOLE CHECKS ===")
    # Loophole A (Problem 1): Non-monotone Picard contraction on (R^2, <=).
    # A(x1, x2) = (0, -x1 / 2) is a 1/2-contraction with unique fixed point (0, 0),
    # yet x = (-1, 1/4) satisfies x <= A(x) = (0, 1/2) while x_2 = 1/4 > 0!
    x = (Fraction(-1), Fraction(1, 4))
    ax = (Fraction(0), -x[0] / 2)
    a2x = (Fraction(0), -ax[0] / 2)
    le_ax = all(x[i] <= ax[i] for i in range(2))
    le_fixed = all(x[i] <= a2x[i] for i in range(2))
    print(f"[Loophole A - Problem 1 without monotonicity] x={x}, A(x)={ax}, x*_A={a2x}: "
          f"x <= A(x) is {le_ax}, yet x <= x*_A is {le_fixed}!")

    # Loophole B (Problems 5, 6, 8): Example 6.2 on [0,1] with phi(t)=1+t, psi(t)=1.
    # Textbook Gronwall bound phi(t)*exp(t) at t=1 is 2*e, whereas exact fixed point
    # x*_A(t) = 2*e^t - 1 gives 2*e - 1 (strictly sharper by 1.0).
    t = 1.0
    loose_bound = (1.0 + t) * math.exp(t)
    exact_fixed_point = 2.0 * math.exp(t) - 1.0
    print(f"[Loophole B - Loose vs. sharp Gronwall bound (Ex 6.2, t=1)] "
          f"classical={loose_bound:.6f} vs exact x*_A={exact_fixed_point:.6f} (gap={loose_bound - exact_fixed_point:.6f}).")


if __name__ == "__main__":
    audit_literature()
    audit_gronwall_loopholes()
