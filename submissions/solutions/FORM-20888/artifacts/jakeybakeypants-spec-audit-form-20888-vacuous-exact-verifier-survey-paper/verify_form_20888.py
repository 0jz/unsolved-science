import re
from fractions import Fraction

SPEC = {
    'id': 'FORM-20888',
    'title': 'A Rubric-Based Survey of Inter-Agent Protocols: Industry Standards, Security Posture, Open Problems, and Three Co-Designed Protocol Extensions',
    'domain': 'Formal Sciences',
    'subfield': 'Cybersecurity & Cryptography',
    'statement': 'Peer-reviewed open frontier (2026, 0 citations) in Computer Science > Cybersecurity & Cryptography. Ready for anti-loophole formalization, benchmarking, or verifiable breakthroughs.',
    'tier': 'tier1_formal',
    'adapter': 'exact_numeric_verifier',
    'criteria': 'Formal proof (Lean 4 / Coq) or exact algebraic/numeric verification with zero approximation, submitted via reproducible PR.',
}


def words(s):
    return set(w for w in re.findall(r'[a-z0-9]+', s.lower()) if len(w) > 3)


# 1. Problem-specific content in the verification spec.
# Content words of the title that are specific to the paper (generic words removed).
generic = {'survey', 'open', 'problems', 'three', 'standards'}
title_specific = words(SPEC['title']) - generic
spec_text_words = words(SPEC['statement']) | words(SPEC['criteria'])
overlap = sorted(title_specific & spec_text_words)
print('title-specific words:', sorted(title_specific))
print('overlap with statement+criteria:', overlap)

# 2. Faithful model of the verifier AS SPECIFIED. The criteria define only
# 'exact numeric verification with zero approximation'. There is no target
# quantity, no reference value and no problem binding, so the only
# implementable check is exact equality of claimed rational values.

def exact_numeric_verifier(payload):
    # Accept iff every claim holds with zero approximation (Fractions).
    for lhs, rhs in payload['claims']:
        if Fraction(lhs[0], lhs[1]) != Fraction(rhs[0], rhs[1]):
            return False
    return len(payload['claims']) > 0


# Payload A: trivial arithmetic tautology, unrelated to inter-agent protocols.
trivial = {'problem_id': 'FORM-20888', 'claims': [((1, 1), (1, 1)), ((2, 4), (1, 2))]}
# Payload B: the same payload relabelled for a totally different problem.
relabelled = dict(trivial, problem_id='ANY-00001')
# Payload C: genuinely false claim, correctly rejected (verifier is not trivially accept-all).
false_claim = {'problem_id': 'FORM-20888', 'claims': [((1, 3), (333, 1000))]}

ra = exact_numeric_verifier(trivial)
rb = exact_numeric_verifier(relabelled)
rc = exact_numeric_verifier(false_claim)
print('trivial tautology accepted for FORM-20888:', ra)
print('same payload accepted for unrelated id:', rb)
print('false claim rejected:', not rc)

# 3. Contradictory research conclusions both pass: nothing ties the numbers
# to any protocol property, so the verifier cannot distinguish them.
# Encode 'protocol X is secure' as 1==1 and 'protocol X is insecure' as 2/2==1.
secure = {'problem_id': 'FORM-20888', 'claims': [((1, 1), (1, 1))]}
insecure = {'problem_id': 'FORM-20888', 'claims': [((2, 2), (1, 1))]}
both = exact_numeric_verifier(secure) and exact_numeric_verifier(insecure)
print('contradictory encoded conclusions both accepted:', both)

# 4. Tier / content mismatch checks.
rubric_survey = 'rubric' in SPEC['title'].lower() and 'survey' in SPEC['title'].lower()
print('title is a rubric-based survey (qualitative):', rubric_survey)
print('tier/adapter demand exact formal/numeric:', SPEC['tier'], SPEC['adapter'])
print('domain label:', SPEC['domain'], '| subfield:', SPEC['subfield'])

assert overlap == [], 'spec unexpectedly names paper-specific content'
assert ra and rb and both and not rc
print('RESULT: spec admits problem-independent trivial passes; no paper-specific target is defined.')
