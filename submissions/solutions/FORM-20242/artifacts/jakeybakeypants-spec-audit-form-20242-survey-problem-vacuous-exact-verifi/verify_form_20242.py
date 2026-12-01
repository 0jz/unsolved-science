from fractions import Fraction

# FORM-20242: survey 'Healthcare in Asymmetrically Smart Future Environments:
# Applications, Challenges and Open Problems' (Electronics 2024, 13(1), 115).
# Catalog metadata: tier1_formal / exact_numeric_verifier, criteria =
# 'Formal proof (Lean 4 / Coq) or exact algebraic/numeric verification with
# zero approximation'. verifier_repo is 'verifiers/pending/form-20242'.
#
# The criteria define no target object, so the only operational reading is:
# accept any payload whose exact rational identity holds. We implement exactly that.

def literal_verifier(problem_id, payload):
    lhs = Fraction(payload['lhs'])
    rhs = Fraction(payload['rhs'])
    return lhs == rhs  # exact, zero approximation, as the criteria demand

statement = ('Peer-reviewed open frontier (2023, 15 citations) in Computer Science > '
             'Artificial Intelligence & Machine Learning. Ready for anti-loophole '
             'formalization, benchmarking, or verifiable breakthroughs.')
nums = [t.strip('(),.') for t in statement.split() if t.strip('(),.').isdigit()]
print('Numeric tokens in the whole problem statement:', nums,
      '(publication year and citation count only: bibliographic metadata, no target quantity)')

# Payloads unrelated to healthcare, smart environments, or AI.
payloads = {
    'trivial 1+1=2': {'lhs': '1/1', 'rhs': '2/2'},
    'arithmetic 1/3+1/6=1/2': {'lhs': str(Fraction(1, 3) + Fraction(1, 6)), 'rhs': '1/2'},
    'claim: open problem SOLVED': {'lhs': '7', 'rhs': '7'},
    'claim: open problem NOT solvable (contradicts previous)': {'lhs': '7', 'rhs': '7'},
}

ids = ['FORM-20242', 'FORM-99999', 'MATH-0001']  # any problem id gives the same verdict
all_pass = True
for name, p in payloads.items():
    verdicts = [literal_verifier(i, p) for i in ids]
    print(f'{name:60s} verdicts across problem ids {ids}: {verdicts}')
    all_pass &= all(verdicts)

# A near-miss correctly fails, so the check is not vacuously permissive, just unrelated to the problem.
print('Approximate payload 0.333333 vs 1/3 passes?', literal_verifier('FORM-20242', {'lhs': '0.333333', 'rhs': '1/3'}))

print('Verifier output depends on problem_id:', len({tuple(literal_verifier(i, p) for i in ids) for p in payloads.values()}) > 1)
print('Number of problem-specific constraints identifiable from spec: 0')
print('RESULT: every contradictory or irrelevant payload is accepted:', all_pass)
assert all_pass
