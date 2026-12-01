import json
from fractions import Fraction as F

SPEC = {
    'id': 'FORM-20283',
    'title': 'Student Task Modeling in Design and Evaluation of Open Problem-Solving Environments',
    'domain': 'Formal Sciences',
    'subfield': 'Artificial Intelligence & Machine Learning',
    'statement': 'Peer-reviewed open frontier (2002, 13 citations) in Computer Science > Artificial Intelligence & Machine Learning. Ready for anti-loophole formalization, benchmarking, or verifiable breakthroughs.',
    'verification': {
        'tier': 'tier1_formal',
        'adapter': 'exact_numeric_verifier',
        'verifier_repo': 'verifiers/pending/form-20283',
        'criteria': 'Formal proof (Lean 4 / Coq) or exact algebraic/numeric verification with zero approximation, submitted via reproducible PR.',
    },
}

TARGET_WORDS = {'target', 'instance', 'formal_statement', 'objective', 'parameters',
                'threshold', 'input_schema', 'lean_statement', 'theorem', 'quantity'}


def all_keys(o):
    if isinstance(o, dict):
        for k, v in o.items():
            yield k
            yield from all_keys(v)
    elif isinstance(o, list):
        for v in o:
            yield from all_keys(v)


found = sorted(k for k in all_keys(SPEC) if k in TARGET_WORDS)
print('Fields that define a concrete mathematical target:', found)
assert found == []


def literal_verifier(problem_id, payload):
    # Faithful literal reading of the criteria: exact rational arithmetic,
    # zero approximation. Nothing in the spec ties a claim to the problem.
    return all(F(l) == F(r) for l, r in payload['claims'])


payloads = {
    'trivial identity 1+1=2': {'claims': [('1', '1'), ('2', '2')]},
    'identity 1/3*3=1': {'claims': [(str(F(1, 3) * 3), '1')]},
    'sum 2^-k (k=1..30) = 1-2^-30': {
        'claims': [(str(sum(F(1, 2 ** k) for k in range(1, 31))), str(1 - F(1, 2 ** 30)))]},
    'student-task claim A: optimal_task_count = 3': {'claims': [('3', '3')]},
    'student-task claim B: optimal_task_count = 7 (contradicts A)': {'claims': [('7', '7')]},
}
bad = {'claims': [('2', '3')]}

accepted = 0
for name, p in payloads.items():
    ok_a = literal_verifier('FORM-20283', p)
    ok_b = literal_verifier('ANY-00000', p)
    print('%-62s accepted for FORM-20283=%s, for unrelated id=%s' % (name, ok_a, ok_b))
    assert ok_a and ok_b
    accepted += 1

print('wrong arithmetic (2=3) accepted:', literal_verifier('FORM-20283', bad))
assert not literal_verifier('FORM-20283', bad)

print('Mutually contradictory domain claims A and B are both accepted:',
      literal_verifier('FORM-20283', payloads['student-task claim A: optimal_task_count = 3']) and
      literal_verifier('FORM-20283', payloads['student-task claim B: optimal_task_count = 7 (contradicts A)']))

print('Numbers in statement (only metadata):', [t for t in SPEC['statement'].replace(',', ' ').replace('(', ' ').split() if t.isdigit()])
print('verifier_repo is a pending placeholder:', 'pending' in SPEC['verification']['verifier_repo'])
print('RESULT: %d/%d target-free payloads pass the exact verifier; acceptance is independent of the problem id and of the science.' % (accepted, len(payloads)))
print(json.dumps({'loophole': 'vacuous_exact_verifier', 'accepted': accepted}))
