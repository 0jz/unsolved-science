"""
FORM-20762 spec audit repro (stdlib only: fractions, math).

The catalog entry for 'Open Problems in Computational Steering of Massive Parallel
Unstructured Grid Based CFD Simulations' (a 2010 VLUDS visualization-workshop paper)
is paired with tier1_formal / exact_numeric_verifier, with criteria:
  'Formal proof (Lean 4 / Coq) or exact algebraic/numeric verification with zero
   approximation'.
The statement is a generic template and contains no formal target predicate, no
parameters, no instance, and no acceptance relation. We implement the criteria
LITERALLY (exact rational arithmetic, zero tolerance) and show:
  1. Problem-independent trivial identities are accepted (vacuous pass).
  2. The acceptance decision does not depend on the problem id at all.
  3. Any honest empirical steering measurement (latency, scaling, residual,
     float data) is rejected by construction, so the tier cannot express the
     actual subject matter (engineering/HPC/visualization).
  4. A CFD-flavoured but irrelevant exact toy (conservation on a 4-cell mesh) also
     passes, though it says nothing about steering of massive parallel runs.
"""
from fractions import Fraction
import math


def literal_verifier(problem_id, payload):
    """Literal reading of the criteria: exact arithmetic, zero approximation.
    Note there is no problem-specific reference object to compare against,
    because the spec defines none."""
    total = Fraction(0)
    for t in payload["terms"]:
        total += Fraction(t)  # Fraction(float) is the exact binary value
    return total == Fraction(payload["equals"])


def main():
    # 1. Vacuous exact claims pass.
    trivial = {"terms": ["1/3", "1/6"], "equals": "1/2"}
    ok_trivial = literal_verifier("FORM-20762", trivial)
    print("trivial identity 1/3+1/6==1/2 accepted for FORM-20762:", ok_trivial)

    # 2. Verdict is independent of problem id: same payload passes everywhere.
    ids = ["FORM-20762", "FORM-00001", "CS-0001", "MATH-99999"]
    verdicts = [literal_verifier(i, trivial) for i in ids]
    print("same payload across unrelated problem ids:", dict(zip(ids, verdicts)))

    # 3. Honest empirical steering measurement is rejected (float data, zero tolerance).
    # e.g. per-step steering latency components in seconds summing to the reported total.
    measured = {"terms": [0.1, 0.2], "equals": 0.3}
    ok_measured = literal_verifier("FORM-20762", measured)
    gap = abs(0.1 + 0.2 - 0.3)
    print("empirical-style float claim 0.1+0.2==0.3 accepted:", ok_measured,
          "(float gap %.3e)" % gap)

    # 4. CFD-flavoured but irrelevant exact toy: flux conservation on a 4-cell
    # unstructured mesh with rational fluxes. Passes, yet has zero bearing on
    # computational steering, parallel scalability, or visualization.
    faces = {  # (cellA, cellB): flux from A to B
        (0, 1): Fraction(3, 7), (1, 2): Fraction(2, 5),
        (2, 3): Fraction(1, 9), (3, 0): Fraction(-1, 4), (0, 2): Fraction(5, 6),
    }
    net = [Fraction(0)] * 4
    for (a, b), f in faces.items():
        net[a] -= f
        net[b] += f
    # global conservation: sum of net cell fluxes is exactly zero for ANY fluxes
    cons_terms = [str(x) for x in net]
    ok_toy = literal_verifier("FORM-20762", {"terms": cons_terms, "equals": "0"})
    print("irrelevant exact mesh-conservation toy accepted:", ok_toy)

    # Number of problem-specific constraints the criteria impose on a payload: 0.
    accepted = sum([ok_trivial, all(verdicts), ok_toy])
    rejected_honest = (not ok_measured)
    print("vacuous/irrelevant exact claims accepted:", accepted, "of 3;",
          "honest float measurement rejected:", rejected_honest)

    assert ok_trivial and all(verdicts) and ok_toy
    assert not ok_measured and gap > 0 and math.isfinite(gap)
    print("PROOF: exact_numeric_verifier criteria accept problem-independent trivial"
          " claims and reject real empirical steering evidence.")


if __name__ == "__main__":
    main()
