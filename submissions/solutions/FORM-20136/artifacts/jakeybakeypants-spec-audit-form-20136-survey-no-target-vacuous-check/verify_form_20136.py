import json
import random
from fractions import Fraction

# Spec fields of FORM-20136 relevant to verification (copied from the catalog entry)
SPEC = {
    "id": "FORM-20136",
    "title": "A survey on self-supervised learning: Recent advances and open problems",
    "domain": "Formal Sciences",
    "statement": "Peer-reviewed open frontier (2025, 32 citations) in Computer Science > Artificial Intelligence & Machine Learning. Ready for anti-loophole formalization, benchmarking, or verifiable breakthroughs.",
    "verification": {
        "tier": "tier1_formal",
        "adapter": "exact_numeric_verifier",
        "criteria": "Formal proof (Lean 4 / Coq) or exact algebraic/numeric verification with zero approximation, submitted via reproducible PR.",
    },
}

# 1. Does the spec define any checkable target at all?
TARGET_MARKERS = ["theorem", "conjecture", "lemma", "bound", "threshold", "dataset",
                  "metric", "input", "schema", "instance", "minimi", "maximi", "construct",
                  "prove that", "show that", "find", "for all", "there exists"]
text = (SPEC["statement"] + " " + SPEC["verification"]["criteria"]).lower()
found = [m for m in TARGET_MARKERS if m in text]
print("target-defining markers found in statement+criteria:", found, "count =", len(found))

# 2. Reference implementation of the verifier exactly as the criteria are written:
#    'exact algebraic/numeric verification with zero approximation' (Fractions, no tolerance)
#    or 'formal proof' (accepted if it contains no sorry/admit/axiom placeholders).
#    Nothing ties a payload to the survey or to any specific open problem, so no claim can be bound to it.
def criteria_verifier(payload):
    if "lean" in payload:
        src = payload["lean"]
        return not any(tok in src for tok in ("sorry", "admit", "axiom"))
    lhs = Fraction(payload["lhs"])
    rhs = Fraction(payload["rhs"])
    return lhs == rhs  # zero approximation

# 3. Trivial, content-free submissions all pass the written criteria.
trivial = [
    {"lhs": "1", "rhs": "1"},
    {"lhs": "2/4", "rhs": "1/2"},
    {"lean": "theorem form_20136_solved : (1 : Nat) + 1 = 2 := rfl"},
    {"lean": "theorem self_supervised_learning_open_problems_resolved : True := trivial"},
]
results = [criteria_verifier(p) for p in trivial]
print("trivial payloads accepted:", results)
assert all(results)

# 4. Large random family of unrelated exact identities: acceptance rate is 100%,
#    i.e. the verifier cannot discriminate a solution from noise.
rng = random.Random(0)
accepted = 0
N = 2000
for _ in range(N):
    a, b, c = rng.randint(1, 10**6), rng.randint(1, 10**6), rng.randint(1, 10**6)
    payload = {"lhs": str(Fraction(a * c, b * c)), "rhs": str(Fraction(a, b))}
    accepted += criteria_verifier(payload)
print(f"random unrelated exact identities accepted: {accepted}/{N}")
assert accepted == N

# 5. Domain/tier mismatch: the source is a survey whose 'open problems' are empirical
#    (representation quality, benchmark generalization, collapse, etc.). Any wrong or false
#    claim about SSL, encoded as a true arithmetic identity, still passes.
false_claim_payload = {"claim_text": "Self-supervised learning is fully solved; collapse is impossible.",
                       "lhs": "1", "rhs": "1"}
print("false scientific claim with a trivially true identity accepted:", criteria_verifier(false_claim_payload))
assert criteria_verifier(false_claim_payload)

print(json.dumps({"verdict": "LOOPHOLE",
                  "detail": "No target theorem or quantity is specified; the exact_numeric_verifier criteria accept vacuous proofs and identities, so a tier1_formal pass carries no information about the surveyed problems."}))
