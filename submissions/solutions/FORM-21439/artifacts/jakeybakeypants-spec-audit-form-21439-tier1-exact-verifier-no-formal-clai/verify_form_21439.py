from fractions import Fraction
import random


def parse_sum(expr):
    # Sum of exact rational terms separated by '+'; each term is parsed by Fraction.
    return sum((Fraction(t.strip()) for t in str(expr).split('+')), Fraction(0))


def exact_numeric_verifier(problem_id, payload):
    # Reference model of the catalog criterion: 'exact algebraic/numeric verification
    # with zero approximation'. The only inputs that can be expressed are exact rational
    # identities lhs == rhs. verifier_repo is 'pending', so no problem-specific
    # predicate exists; note problem_id is never consulted.
    lhs = parse_sum(payload['lhs'])
    rhs = parse_sum(payload['rhs'])
    return lhs == rhs


def main():
    # 1. A trivial tautology unrelated to the source paper is accepted for FORM-21439.
    trivial = {'lhs': '1/3 + 1/6', 'rhs': '1/2'}
    ids = ['FORM-21439', 'CS-0001', 'MATH-0002', 'BIO-0003', 'PHYS-0004']
    res = {i: exact_numeric_verifier(i, trivial) for i in ids}
    print('trivial identity 1/3+1/6 == 1/2 accepted per problem id:', res)
    assert all(res.values())
    assert len(set(res.values())) == 1  # verdict independent of problem id

    # 2. Mass-produce accepted payloads with zero relevance to safety/security/feminist epistemology.
    rng = random.Random(0)
    accepted = 0
    n = 2000
    for _ in range(n):
        a, c = rng.randint(1, 50), rng.randint(1, 50)
        b, d = rng.randint(1, 50), rng.randint(1, 50)
        payload = {'lhs': f'{a}/{b} + {c}/{d}', 'rhs': f'{a*d + b*c}/{b*d}'}
        if exact_numeric_verifier('FORM-21439', payload):
            accepted += 1
    print(f'random true rational identities accepted for FORM-21439: {accepted}/{n}')
    assert accepted == n

    # 3. The payload language cannot express the paper's content at all.
    expressible = True
    try:
        exact_numeric_verifier('FORM-21439', {'lhs': 'safety paradigm shift', 'rhs': 'security'})
    except ValueError:
        expressible = False
    print('can the paper claim (safety vs security paradigm) be encoded in payload?', expressible)
    assert not expressible

    print('RESULT: tier1_formal/exact_numeric_verifier has no formal statement tied to FORM-21439;')
    print('any exact arithmetic tautology satisfies the criterion, so a PR can claim a verified')
    print('solution to a qualitative sociotechnical position paper without addressing it.')


main()
