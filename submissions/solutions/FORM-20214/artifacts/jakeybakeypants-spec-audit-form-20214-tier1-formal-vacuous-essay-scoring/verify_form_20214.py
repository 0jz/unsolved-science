from fractions import Fraction
import random

# Model of the FORM-20214 verification criteria: 'exact algebraic/numeric verification
# with zero approximation'. The spec defines NO target quantity, dataset, metric, or threshold.

def exact_numeric_verifier(claim):
    # Generic exact check: accepts any claim whose two exact rational sides are equal.
    return Fraction(claim['lhs']) == Fraction(claim['rhs'])

# Exploit 1: a vacuous identity unrelated to Indonesian essay scoring is accepted.
vacuous = {'lhs': '1/3', 'rhs': '2/6'}
print('Exploit 1 vacuous claim accepted:', exact_numeric_verifier(vacuous))

# Exploit 2: exact QWK on a self-chosen fixed dataset, solved by a lookup-table memorizer.
def qwk(a, b, K=5):
    n = len(a)
    O = [[0] * K for _ in range(K)]
    for x, y in zip(a, b):
        O[x - 1][y - 1] += 1
    ha = [sum(1 for x in a if x == i + 1) for i in range(K)]
    hb = [sum(1 for y in b if y == i + 1) for i in range(K)]
    num = Fraction(0)
    den = Fraction(0)
    for i in range(K):
        for j in range(K):
            w = Fraction((i - j) ** 2, (K - 1) ** 2)
            num += w * O[i][j]
            den += w * Fraction(ha[i] * hb[j], n)
    if den == 0:
        return None
    return 1 - num / den

filler = ['saya', 'sekolah', 'buku', 'guru', 'belajar', 'rumah', 'teman', 'kota', 'air', 'makan']

def make(n, rng):
    out = []
    for _ in range(n):
        s = rng.randint(1, 5)
        L = 20 * s + rng.randint(-5, 5)
        text = ' '.join(rng.choice(filler) for _ in range(L)) + ' #%d' % rng.randint(0, 10**9)
        out.append((text, s))
    return out

rng = random.Random(0)
train = make(60, rng)      # the 'benchmark' the submitter chooses
held = make(200, random.Random(12345))  # fresh essays never seen

table = {t: s for t, s in train}
memorizer = lambda t: table.get(t, 3)
length_model = lambda t: max(1, min(5, round(len(t.split()) / 20)))

q_mem_train = qwk([s for _, s in train], [memorizer(t) for t, _ in train])
q_mem_held = qwk([s for _, s in held], [memorizer(t) for t, _ in held])
q_len_held = qwk([s for _, s in held], [length_model(t) for t, _ in held])

print('Memorizer exact QWK on submitter-chosen set:', q_mem_train, '(exact Fraction, zero approximation)')
print('Memorizer exact QWK on fresh held-out set  :', q_mem_held)
print('Length-model QWK on held-out (float)       :', float(q_len_held))
claim = {'lhs': str(q_mem_train), 'rhs': '1'}
print('Verifier accepts perfect-scoring memorizer claim:', exact_numeric_verifier(claim))
assert exact_numeric_verifier(vacuous) and exact_numeric_verifier(claim)
assert q_mem_held == 0
print('PROOF: exact verification passes for vacuous and overfit claims; it cannot certify scoring ability.')
