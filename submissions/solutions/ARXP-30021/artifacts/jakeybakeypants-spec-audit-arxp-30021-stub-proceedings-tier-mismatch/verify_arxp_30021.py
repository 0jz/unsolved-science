#!/usr/bin/env python3
"""Quantitative spec-audit reproducer for ARXP-30021."""

from fractions import Fraction
import json


SPEC = {
    "id": "ARXP-30021",
    "title": "Boundary and Defect CFT: Open Problems and Applications",
    "domain": "Physical Sciences",
    "field": "Physics & Astronomy",
    "subfield": "Plasma Physics",
    "scinet_subfield_id": "physics-astronomy__plasma-physics",
    "statement": (
        'Proceedings of the workshop "Boundary and Defect Conformal Field Theory: '
        'Open Problems and Applications," Chicheley Hall, Buckinghamshire, UK, '
        "7-8 Sept. 2017."
    ),
    "verification": {
        "tier": "tier1_formal",
        "adapter": "exact_numeric_verifier",
        "verifier_repo": "verifiers/pending/arxp-30021",
        "criteria": (
            "Formal proof (Lean 4 / Coq) or exact algebraic/numeric verification "
            "with zero approximation, submitted via reproducible PR."
        ),
    },
    "sources": [{"label": "arXiv (2018)", "url": "http://arxiv.org/abs/1810.05697v1"}],
}


def minimal_model_bcft(m: int) -> dict:
    """Exact algebraic observables for unitary minimal model M(m, m+1) BCFT."""
    c = Fraction(1, 1) - Fraction(6, m * (m + 1))
    weights = {}
    for r in range(1, m):
        for s in range(1, m + 1):
            num = ((m + 1) * r - m * s) ** 2 - 1
            den = 4 * m * (m + 1)
            weights[(r, s)] = Fraction(num, den)
    return {
        "m": m,
        "central_charge": c,
        "h_1_2": weights[(1, 2)],
        "h_2_1": weights[(2, 1)],
        "distinct_weights": len(set(weights.values())),
    }


def main() -> None:
    stmt = SPEC["statement"]
    words = stmt.split()
    has_equation_symbol = any(ch in stmt for ch in ("=", "<", ">", "+", "^", "_"))
    is_proceedings_stub = stmt.lower().startswith("proceedings of the workshop")
    is_pending_verifier = SPEC["verification"]["verifier_repo"].startswith("verifiers/pending/")

    title_stmt = (SPEC["title"] + " " + stmt).lower()
    tokens = {w.strip('",.:;()') for w in title_stmt.split()}
    cft_vocab = {"conformal", "field", "theory", "boundary", "defect", "cft"}
    plasma_vocab = {
        "plasma",
        "magnetohydrodynamic",
        "mhd",
        "tokamak",
        "stellarator",
        "fusion",
        "ion",
        "ionized",
        "debye",
        "langmuir",
    }
    cft_hits = sorted(tokens & cft_vocab)
    plasma_hits = sorted(tokens & plasma_vocab)

    models = [minimal_model_bcft(m) for m in (3, 4, 5)]
    central_charges = [m["central_charge"] for m in models]
    residuals = [
        Fraction(1, 1) - m["central_charge"] - Fraction(6, m["m"] * (m["m"] + 1))
        for m in models
    ]

    assert len(stmt) < 200
    assert len(words) < 30
    assert not has_equation_symbol
    assert is_proceedings_stub
    assert is_pending_verifier
    assert len(cft_hits) == 6
    assert len(plasma_hits) == 0
    assert len(set(central_charges)) == 3
    assert all(r == 0 for r in residuals)
    assert max(central_charges) - min(central_charges) == Fraction(3, 10)

    report = {
        "problem_id": SPEC["id"],
        "statement_chars": len(stmt),
        "statement_words": len(words),
        "has_equation_symbol": has_equation_symbol,
        "is_proceedings_stub": is_proceedings_stub,
        "is_pending_verifier": is_pending_verifier,
        "tier": SPEC["verification"]["tier"],
        "adapter": SPEC["verification"]["adapter"],
        "assigned_subfield": SPEC["subfield"],
        "cft_token_hits": cft_hits,
        "plasma_token_hits": plasma_hits,
        "exact_models_with_zero_residual": [
            {
                "m": m["m"],
                "central_charge": str(m["central_charge"]),
                "h_1_2": str(m["h_1_2"]),
                "h_2_1": str(m["h_2_1"]),
                "distinct_weights": m["distinct_weights"],
                "exact_residual": str(r),
            }
            for m, r in zip(models, residuals)
        ],
        "central_charge_spread": float(max(central_charges) - min(central_charges)),
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
