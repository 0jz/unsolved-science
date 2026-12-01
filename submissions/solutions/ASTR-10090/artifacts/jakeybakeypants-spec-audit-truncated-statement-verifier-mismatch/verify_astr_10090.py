import re

spec = {
    'id': 'ASTR-10090',
    'title': 'Is there other life in the Solar System? Especially',
    'subfield': 'Optics & Photonics',
    'field': 'Physics & Astronomy',
    'statement': 'Is there other life in the Solar System? Especially:',
    'verification': {
        'tier': 'tier1_formal',
        'adapter': 'exact_numeric_verifier',
        'criteria': 'Formal proof (Lean 4 / Coq) or exact algebraic/numeric verification with zero approximation, submitted via reproducible PR.',
    },
    'source_type': 'wikipedia_unsolved',
}

st = spec['statement']
ti = spec['title']
print('== Defect 1: truncated statement/title ==')
print('statement length:', len(st), 'chars ->', repr(st))
print('statement ends with colon (dangling list intro):', st.rstrip().endswith(':'))
print('title ends with dangling adverb "Especially":', ti.rstrip().endswith('Especially'))
after = st.split('Especially', 1)[1].strip(' :')
print('characters of content after "Especially":', len(after))
q = st.count('?')
print('question marks:', q, '(only the generic question; no concrete sub-question survives)')
assert st.rstrip().endswith(':') and len(after) == 0

print()
print('== Defect 2: subfield misclassification ==')
optics_terms = ['optic', 'photon', 'laser', 'lens', 'refract', 'wavelength', 'interferom', 'fiber']
astrobio_terms = ['life', 'solar system', 'mars', 'europa', 'enceladus', 'titan', 'biosignature']
text = (ti + ' ' + st).lower()
opt_hits = [t for t in optics_terms if t in text]
bio_hits = [t for t in astrobio_terms if t in text]
print('optics/photonics keyword hits in title+statement:', opt_hits, '(count', len(opt_hits), ')')
print('astrobiology/planetary keyword hits:', bio_hits, '(count', len(bio_hits), ')')
print('catalog subfield:', spec['subfield'], '| id prefix ASTR, field:', spec['field'])
assert len(opt_hits) == 0 and len(bio_hits) >= 2

print()
print('== Defect 3: verifier contract incompatible with an empirical question ==')
crit = spec['verification']['criteria'].lower()
needs_formal = bool(re.search(r'formal proof|exact algebraic|zero approximation', crit))
print('criteria demand formal proof / zero-approximation exactness:', needs_formal)
# What a formal/exact checker needs: a formal predicate, a numeric target, or a tolerance-free equality.
required_formal_objects = ['formal predicate', 'target value', 'input schema', 'acceptance threshold']
mentioned = [o for o in ['predicate', 'target', 'schema', 'threshold', 'biosignature', 'detection', 'confidence'] if o in (st + ' ' + crit).lower()]
print('formal objects the spec would need to define:', required_formal_objects)
print('relevant terms actually present in statement+criteria:', mentioned)
print('Question is empirical (existence of extant/extinct extraterrestrial life); no Lean/Coq statement or exact numeric identity can be derived from it.')

# Gaming demonstration: with no target value / schema, any exact-valued payload is equally (in)valid.
def vacuous_exact_checker(payload, target=None):
    # With target undefined, the only possible exact-equality check is self-consistency.
    return payload == payload
candidates = [0, 1, 42, 'yes', 'no', {'life_on_mars': True}, {'life_on_mars': False}]
results = [vacuous_exact_checker(c) for c in candidates]
print('payloads accepted by a checker with undefined target:', sum(results), 'of', len(candidates))
assert all(results)

print()
print('RESULT: spec is a truncated stub (0 chars after list intro), mis-filed under Optics & Photonics (0 optics keywords),')
print('and bound to a formal/exact verifier that has no formal object to check -> contradictory, unverifiable, gameable.')
