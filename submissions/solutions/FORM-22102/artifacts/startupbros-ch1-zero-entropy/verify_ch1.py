""""""
import itertools
import random
from fractions import Fraction as F


def example56_law(l):
    """Law of (X_1..X_l), X_n = Y_n 1[Y_{n+1}=1], Y_1..Y_{l+1} iid uniform +-1."""
    law = {}
    for ys in itertools.product((-1, 1), repeat=l + 1):
        w = tuple(ys[i] if ys[i + 1] == 1 else 0 for i in range(l))
        law[w] = law.get(w, F(0)) + F(1, 2 ** (l + 1))
    return law


def expect(law, f):
    return sum(p * f(w) for w, p in law.items())


def prod_over(w, A):
    r = 1
    for j in A:
        r *= w[j]
    return r


def first_nonzero_moment(law, l):
    for r in range(1, l + 1):
        for A in itertools.combinations(range(l), r):
            if expect(law, lambda w: prod_over(w, A)) != 0:
                return A
    return None


def supp(w):
    return [j for j, v in enumerate(w) if v != 0]


def cylinder_mass(law, w):
    S = supp(w)
    return sum(p for v, p in law.items() if all(v[j] == w[j] for j in S))


n_checks = 0

for l in range(1, 8):
    law = example56_law(l)
    assert sum(law.values()) == 1
    assert first_nonzero_moment(law, l) is None, l
    n_checks += 2 ** l - 1
val = expect(example56_law(2), lambda w: w[0] ** 2 * w[1])
assert val == F(1, 4), val
n_checks += 1
print("Example 5.6 multilinear moments vanish for l<=7; E(X1^2 X2) =", val)

for l in range(1, 7):
    law = example56_law(l)
    for w in itertools.product((-1, 0, 1), repeat=l):
        S = supp(w)
        s = len(S)
        pw = law.get(w, F(0))
        cyl = cylinder_mass(law, w)
        assert pw <= cyl <= F(1, 2 ** s), (w, pw, cyl)
        n_checks += 1
        if l == 5:
            def prod_factor(v):
                r = 1
                for j in S:
                    r *= 1 + w[j] * v[j]
                return r
            lhs = expect(law, prod_factor)
            rhs = sum(prod_over(w, A) * expect(law, lambda v, A=A: prod_over(v, A))
                      for r in range(0, s + 1) for A in itertools.combinations(S, r))
            assert lhs == rhs == 1, (w, lhs, rhs)
            assert lhs >= 2 ** s * cyl
            n_checks += 1
print("P(w) <= P(cylinder on supp w) <= 2^-|supp w|")


# random splitting-tree laws
def random_tree_law(l, rng):
    law = {tuple([0] * l): F(1)}
    for _ in range(rng.randint(1, 3 * l)):
        w = rng.choice(sorted(law))
        zs = [j for j in range(l) if w[j] == 0]
        if not zs:
            continue
        j = rng.choice(zs)
        frac = F(rng.randint(1, 4), 4)
        m = law[w]
        law[w] = m * (1 - frac)
        if law[w] == 0:
            del law[w]
        for sgn in (-1, 1):
            v = w[:j] + (sgn,) + w[j + 1:]
            law[v] = law.get(v, F(0)) + m * frac / 2
    return law


rng = random.Random(20261130)
nontrivial = 0
for trial in range(60):
    l = rng.randint(2, 7)
    law = random_tree_law(l, rng)
    assert sum(law.values()) == 1
    assert first_nonzero_moment(law, l) is None
    for w, p in law.items():
        assert p <= cylinder_mass(law, w) <= F(1, 2 ** len(supp(w)))
        n_checks += 1
    d = expect(law, lambda w: len(supp(w))) / l
    if d > 0:
        t = d * l / 2
        big = [w for w in law if len(supp(w)) >= t]
        mass = sum(law[w] for w in big)
        assert mass >= d / 2
        assert all(law[w] ** 2 * 4 ** len(supp(w)) <= 1 for w in big)
        assert all(F(len(supp(w))) >= t for w in big)
        assert F(len(big)) * F(1, 1) >= mass * min(F(2) ** len(supp(w)) for w in big)
        nontrivial += 1
        n_checks += 1
print("60 tree laws; %d with nonzero support density" % nontrivial)
print("checks:", n_checks)
