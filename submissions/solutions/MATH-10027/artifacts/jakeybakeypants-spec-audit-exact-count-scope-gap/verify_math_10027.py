from itertools import combinations, permutations
from math import prod


def det4(rows):
    total = 0
    for p in permutations(range(4)):
        inversions = sum(p[i] > p[j] for i in range(4) for j in range(i + 1, 4))
        total += (-1) ** inversions * prod(rows[i][p[i]] for i in range(4))
    return total


def graph(a, b, c, d):
    return ((1, 0, a, c), (0, 1, b, d))


def incidence_form(matrix):
    a, b, c, d = matrix
    # det((s,t), A(s,t)) = c*s*s + (d-a)*s*t - b*t*t.
    return c, d - a, -b


def evaluate(form, s, t):
    a, b, c = form
    return a*s*s + b*s*t + c*t*t


u = ((1, 0, 0, 0), (0, 1, 0, 0))
v = ((0, 0, 1, 0), (0, 0, 0, 1))
w = graph(1, 0, 0, 1)
finite = (2, 0, 0, 3)
special = (2, 0, 0, 2)
for label, matrix in [('finite', finite), ('special', special)]:
    lines = (u, v, w, graph(*matrix))
    determinants = [det4(x + y) for x, y in combinations(lines, 2)]
    assert all(determinants)
    print(f'{label}: all six pairwise-skew determinants are nonzero: {determinants}')

# A line meeting u and v joins a point of each. Meeting w forces their
# two-coordinate directions to agree, so all candidates are indexed by [s:t].
# Such a candidate meets graph(A) exactly when A(s,t) is proportional to (s,t).
f = incidence_form(finite)
g = incidence_form(special)
assert f == (0, 1, 0) and g == (0, 0, 0)
witnesses = {(1, n) for n in range(-50, 51)} | {(0, 1)}
assert all(evaluate(g, s, t) == 0 for s, t in witnesses)
assert {(s, t) for s, t in witnesses if evaluate(f, s, t) == 0} == {(1, 0), (0, 1)}
print('Finite instance: incidence equation s*t = 0, exactly 2 projective transversals.')
print(f'Special instance: incidence equation 0 = 0, infinitely many transversals ({len(witnesses)} distinct rational witnesses checked).')
