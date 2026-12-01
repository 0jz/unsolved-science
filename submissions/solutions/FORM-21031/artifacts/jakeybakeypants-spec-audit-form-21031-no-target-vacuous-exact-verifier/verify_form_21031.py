from fractions import Fraction
from math import comb

# Catalog entry FORM-21031 (verification-relevant fields only)
spec = {
    'id': 'FORM-21031',
    'title': 'Foundations and Frontiers in Theoretical Computer Science: A Review of Key Concepts and Open Problems',
    'statement': 'Peer-reviewed open frontier (2025, 0 citations) in Computer Science > Algorithms & Theory of Computation. Ready for anti-loophole formalization, benchmarking, or verifiable breakthroughs.',
    'verification': {
        'tier': 'tier1_formal',
        'adapter': 'exact_numeric_verifier',
        'verifier_repo': 'verifiers/pending/form-21031',
        'criteria': 'Formal proof (Lean 4 / Coq) or exact algebraic/numeric verification with zero approximation, submitted via reproducible PR.',
    },
}

print('== Part 1: the spec names no target object ==')
target_keys = ['target', 'instance', 'predicate', 'formal_statement', 'input_schema', 'theorem', 'objective']
flat = set(spec) | set(spec['verification'])
missing = [k for k in target_keys if k not in flat]
print('target-defining keys missing:', missing)
assert len(missing) == len(target_keys)
print('verifier_repo is pending:', spec['verification']['verifier_repo'])


def literal_verifier(payload):
    # Literal implementation of the criteria: a Lean/Coq proof that compiles
    # (sorry-free), OR an exact zero-approximation numeric equality.
    # Nothing in the spec binds the payload to a particular statement.
    if payload['mode'] == 'lean':
        src = payload['source']
        return ('sorry' not in src and 'axiom' not in src
                and src.strip().split()[0] in ('theorem', 'lemma', 'example'))
    if payload['mode'] == 'numeric':
        return Fraction(payload['lhs']) == Fraction(payload['rhs'])
    return False


print()
print('== Part 2: contradictory claims both pass; trivial payloads pass ==')
sub_a = {'mode': 'lean', 'claim': 'P = NP', 'source': 'theorem t : True := trivial'}
sub_b = {'mode': 'lean', 'claim': 'P != NP', 'source': 'theorem t : True := trivial'}
sub_c = {'mode': 'numeric', 'claim': 'resolves a TCS open problem', 'lhs': '1/3', 'rhs': '2/6'}
ra, rb, rc = literal_verifier(sub_a), literal_verifier(sub_b), literal_verifier(sub_c)
print('claim P = NP   (proof of True)  accepted:', ra)
print('claim P != NP  (proof of True)  accepted:', rb)
print('numeric 1/3 == 2/6 accepted:', rc)
assert ra and rb and rc

print()
print('== Part 3: exact finite verification cannot certify asymptotic claims ==')
# Claim: 'running time T(n)=2^n is polynomial'. Degree-12 polynomial
# p(n) = sum_{k<=12} C(n,k) matches 2^n EXACTLY (Fractions) for n = 0..12.


def p(n):
    return sum(Fraction(comb(n, k)) for k in range(13))


checked = list(range(13))
all_exact = all(p(n) == Fraction(2 ** n) for n in checked)
print('exact equality p(n)==2^n on n=0..12:', all_exact)
print('n=13: p =', p(13), ' 2^n =', 2 ** 13, ' differ:', p(13) != 2 ** 13)
assert all_exact and p(13) != 2 ** 13
print('Exact zero-approximation check passes on the finite range, yet the polynomial-time claim is false.')

print()
print('CONCLUSION: the tier1_formal/exact_numeric_verifier spec has no concrete target, so vacuous proofs and')
print('contradictory claims all satisfy the criteria; finite exact checks do not certify asymptotic claims.')
