from fractions import Fraction as F
import itertools

N_PASS = 12   # grid used by a 'finite exact' checker
N_FINE = 30   # finer grid, contains the N_PASS grid points

def on_grid(x, n):
    return (x * n).denominator == 1

def fake_T(x, y):
    # Lukasiewicz t-norm on pairs of 1/12-grid points, min elsewhere.
    # It is NOT a t-norm (not associative), but a finite exact grid check cannot see that.
    if on_grid(x, N_PASS) and on_grid(y, N_PASS):
        return max(F(0), x + y - 1)
    return min(x, y)

def grid(n):
    return [F(k, n) for k in range(n + 1)]

def axioms_on(T, pts):
    bad = []
    one = F(1)
    for x in pts:
        if T(x, one) != x:
            bad.append(('boundary', x))
    for x, y in itertools.product(pts, pts):
        if T(x, y) != T(y, x):
            bad.append(('comm', x, y))
    for x, xp, y in itertools.product(pts, pts, pts):
        if x <= xp and T(x, y) > T(xp, y):
            bad.append(('mono', x, xp, y))
    for x, y, z in itertools.product(pts, pts, pts):
        if T(T(x, y), z) != T(x, T(y, z)):
            bad.append(('assoc', x, y, z))
    return bad

# 1. Exact rational (zero approximation) check on the coarse grid: passes.
bad_coarse = axioms_on(fake_T, grid(N_PASS))
print('coarse 1/12 grid: exact-arithmetic violations =', len(bad_coarse))
assert len(bad_coarse) == 0

# 2. Explicit exact counterexample to associativity.
a, b, c = F(1, 2), F(1, 2), F(1, 5)
l = fake_T(fake_T(a, b), c)
r = fake_T(a, fake_T(b, c))
print('T(T(1/2,1/2),1/5) =', l, ' T(1/2,T(1/2,1/5)) =', r)
assert l != r

# 3. Count associativity violations on the finer 1/30 grid.
pts = grid(N_FINE)
viol = sum(1 for x, y, z in itertools.product(pts, pts, pts)
           if fake_T(fake_T(x, y), z) != fake_T(x, fake_T(y, z)))
print('fine 1/30 grid: associativity violations =', viol, 'of', len(pts) ** 3)
assert viol > 0

# 4. The opposite failure: a float 'numeric' verifier rejects a genuine t-norm (product).
n = 20
fp = [k / n for k in range(n + 1)]
fbad = sum(1 for x, y, z in itertools.product(fp, fp, fp)
           if (x * y) * z != x * (y * z))
print('float product t-norm assoc failures on 1/20 grid:', fbad, 'of', len(fp) ** 3)
assert fbad > 0

# 5. Exact Fractions accept the genuine product t-norm on the same grid.
prod = lambda x, y: x * y
fr = grid(n)
fexact = sum(1 for x, y, z in itertools.product(fr, fr, fr)
             if prod(prod(x, y), z) != prod(x, prod(y, z)))
print('exact Fraction product t-norm assoc failures:', fexact)
assert fexact == 0

print('CONCLUSION: a finite exact check accepts a non-t-norm; a float check rejects a true t-norm; '
      'no universally quantified claim is certified and no concrete target is specified.')
