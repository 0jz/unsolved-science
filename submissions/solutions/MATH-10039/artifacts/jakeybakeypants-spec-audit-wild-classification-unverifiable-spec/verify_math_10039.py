import itertools
from fractions import Fraction

# ---------- helpers (stdlib only) ----------
def mm(X, Y, n, p=None):
    Z = [[sum(X[i][k] * Y[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
    if p:
        Z = [[v % p for v in r] for r in Z]
    return Z

def tr(X):
    return sum(X[i][i] for i in range(len(X)))

def ident(n):
    return [[Fraction(int(i == j)) for j in range(n)] for i in range(n)]

# ---------- Part 1: statement has no field -> 'classification' is ill-posed ----------
# Over a finite field F_p the number of simultaneous-conjugation classes of pairs in M_2(F_p)
# is a finite number computed exactly by Burnside: (1/|G|) * sum_g |C_M(g)|^2.
def orbit_count(p):
    mats = [((a, b), (c, d)) for a in range(p) for b in range(p) for c in range(p) for d in range(p)]
    G = [m for m in mats if (m[0][0] * m[1][1] - m[0][1] * m[1][0]) % p != 0]
    total = 0
    for g in G:
        gl = [list(r) for r in g]
        cnt = 0
        for x in mats:
            xl = [list(r) for r in x]
            if mm(gl, xl, 2, p) == mm(xl, gl, 2, p):
                cnt += 1
        total += cnt * cnt
    assert total % len(G) == 0
    return len(G), total // len(G)

print('Part 1: exact orbit counts of PAIRS in M_2(F_p) under GL_2(F_p) (Burnside)')
for p in (2, 3, 5):
    g, o = orbit_count(p)
    print(f'  p={p}: |GL2|={g}, number of classes = {o}  (finite, fully enumerable)')
print('  Over C the same question has a continuous moduli of dimension n^2+1 for m=2 generators')
print('  ((m-1)n^2+1), e.g. n=2:5, n=3:10, n=4:17. The statement never fixes the field,')
print('  n, or what counts as a classification; a finite-field table passes any exact check.')

# ---------- Part 2: trace-invariant verifier gives false positives ----------
# An 'exact numeric' check that compares tr(word(A,B)) over all words looks rigorous but only
# detects the semisimple part. Pair P=(N,0), N nilpotent, vs Q=(0,0): identical traces of all
# words, yet NOT simultaneously conjugate (conjugation fixes the zero matrix).
n = 2
N = [[Fraction(0), Fraction(1)], [Fraction(0), Fraction(0)]]
Z = [[Fraction(0)] * 2 for _ in range(2)]
P = (N, Z)
Q = (Z, Z)

def word_trace(pair, w):
    M = ident(n)
    for ch in w:
        M = mm(M, pair[int(ch)], n)
    return tr(M)

max_len = 6
words = [''.join(t) for L in range(1, max_len + 1) for t in itertools.product('01', repeat=L)]
equal = all(word_trace(P, w) == word_trace(Q, w) for w in words)
print(f'\nPart 2: compared tr(word) for {len(words)} words of length <= {max_len}: all equal = {equal}')
print('  P=(N,0) has nonzero first matrix; Q=(0,0) has zero first matrix.')
print('  A conjugate of 0 is 0, so P and Q are NOT conjugate:', P[0] != Q[0])
assert equal and P[0] != Q[0]

# Same phenomenon at n=3 with a Jordan block pair vs diagonalizable-trace twin
J = [[Fraction(v) for v in r] for r in [[1, 1], [0, 1]]]
D = [[Fraction(v) for v in r] for r in [[1, 0], [0, 1]]]
P2, Q2 = (J, J), (D, D)
eq2 = all(word_trace(P2, w) == word_trace(Q2, w) for w in words if len(w) <= 1) and tr(J) == tr(D)
print('  Also (J,J) vs (I,I): tr A, tr B equal =', eq2, '; J != I as matrices and I is central, so not conjugate.')
print('  (higher-word traces differ for this pair, so only the nilpotent example is a full false positive)')

print('\nCONCLUSION: statement lacks field, n, and a definition of classification; verification text')
print('("exact algebraic/numeric verification") has no checkable target, so finite-field tables or')
print('trace-invariant checks (blind to nilpotent/non-semisimple data) can be submitted as "verified".')
