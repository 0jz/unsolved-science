import json
from fractions import Fraction

SPEC = {
    'id': 'FORM-20514',
    'title': 'Agentic AI Safety: A Structured Review of Open Problems and Their Regulatory Anchoring',
    'statement': 'Peer-reviewed open frontier (2026, 3 citations) in Computer Science > Artificial Intelligence & Machine Learning. Ready for anti-loophole formalization, benchmarking, or verifiable breakthroughs.',
    'verification': {
        'tier': 'tier1_formal',
        'adapter': 'exact_numeric_verifier',
        'verifier_repo': 'verifiers/pending/form-20514',
        'criteria': 'Formal proof (Lean 4 / Coq) or exact algebraic/numeric verification with zero approximation, submitted via reproducible PR.',
    },
}

# 1. Does the spec define any formal target? Look for problem-specific content.
title_terms = {'agentic', 'safety', 'regulatory', 'anchoring', 'review', 'open', 'problems'}
bag = (SPEC['statement'] + ' ' + SPEC['verification']['criteria']).lower()
overlap = sorted(t for t in title_terms if t in bag)
print('title terms appearing in statement+criteria:', overlap)
formal_markers = ['theorem', 'lemma', 'bound', 'constant', 'target value', 'instance', 'conjecture', 'predicate', 'invariant']
found = [m for m in formal_markers if m in bag]
print('formal-target markers found:', found)
print('verifier_repo:', SPEC['verification']['verifier_repo'], '(pending = no executable verifier)')

# 2. Literal implementation of the stated criterion: exact rational arithmetic, zero approximation.
# Nothing in the spec says WHICH quantity must be computed, so the target is a free parameter
# chosen by the submitter.
def literal_verifier(payload, problem_id):
    claims = payload.get('claims', [])
    if not claims:
        return False
    for c in claims:
        lhs = sum((Fraction(x) for x in c['lhs']), Fraction(0))
        if lhs != Fraction(c['rhs']):
            return False
    return True

trivial = {'claims': [{'lhs': ['1/3', '1/3', '1/3'], 'rhs': '1'},
                      {'lhs': ['2', '2'], 'rhs': '4'}]}
results = {pid: literal_verifier(trivial, pid)
           for pid in ['FORM-20514', 'FORM-00001', 'CS-0001', 'PHYS-12345', 'BIO-99999']}
print('same trivial payload accepted for unrelated problem ids:', results)

# 3. Mutually contradictory 'resolutions' of the review's open question both pass.
payload_safe = {'label': 'agentic AI safety open problems are resolved', 'claims': [{'lhs': ['1/2', '1/2'], 'rhs': '1'}]}
payload_unsafe = {'label': 'agentic AI safety open problems are NOT resolved', 'claims': [{'lhs': ['7', '5'], 'rhs': '12'}]}
acc = (literal_verifier(payload_safe, 'FORM-20514'), literal_verifier(payload_unsafe, 'FORM-20514'))
print('contradictory labelled payloads both accepted:', acc)

# 4. A false claim is rejected, so the verifier is non-vacuous but entirely unlinked to the problem.
bad = {'claims': [{'lhs': ['1/3', '1/3'], 'rhs': '1'}]}
print('false arithmetic rejected:', not literal_verifier(bad, 'FORM-20514'))

assert not found and all(results.values()) and all(acc) and not literal_verifier(bad, 'FORM-20514')
print('PROOF: acceptance depends only on submitter-chosen arithmetic, never on FORM-20514 content.')
