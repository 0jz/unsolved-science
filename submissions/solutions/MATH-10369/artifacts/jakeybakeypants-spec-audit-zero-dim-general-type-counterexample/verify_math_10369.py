import math

# Audit of MATH-10369 (Bombieri-Lang). The catalog statement is:
# 'K-rational points on a variety of general type over a number field K are
#  not a dense set in Zariski topology.'
# It has no hypotheses (positive dimension, smooth projective, geometrically
# irreducible). Taken literally it is FALSE for X = Spec K, a 0-dimensional variety.

def kodaira_dim_from_plurigenera(P, ms):
    # Kodaira dimension = growth exponent of P_m ~ m^kappa (or -inf if P_m = 0 for all m).
    if all(P(m) == 0 for m in ms):
        return float('-inf')
    xs = [math.log(m) for m in ms]
    ys = [math.log(P(m)) for m in ms]
    n = len(xs)
    mx, my = sum(xs) / n, sum(ys) / n
    return sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sum((x - mx) ** 2 for x in xs)

ms = list(range(20, 400, 10))

# Case 1: X = Spec K (a point over K, dim 0). omega_X is trivial, so P_m = h^0(O) = 1 for all m.
P_point = lambda m: 1
k0 = kodaira_dim_from_plurigenera(P_point, ms)
print('X = Spec K: dim = 0, Kodaira dim (growth exponent of P_m) = %.6f' % k0)
print('  general type iff kappa == dim  ->', round(k0) == 0)

# Zariski topology on a one-point space: opens are {} and X. K-points = {the point}.
X = frozenset({'pt'})
opens = [frozenset(), X]
closed = [X - U for U in opens]
Kpoints = frozenset({'pt'})
closure = X
for C in closed:
    if Kpoints <= C and len(C) < len(closure):
        closure = C
print('  closure of K-points == X (Zariski dense):', closure == X)
print('  => literal statement fails for this "variety of general type".')

# Case 2: sanity check that the same criterion recovers the intended case
# (curves of genus g: P_m = (2m-1)(g-1) for m>=2, so kappa = 1 iff g>=2).
for g in (0, 1, 2, 3):
    P = lambda m, g=g: max((2 * m - 1) * (g - 1), 0) if g != 1 else 1
    if g == 0:
        P = lambda m: 0
    k = kodaira_dim_from_plurigenera(P, ms)
    print('curve genus %d: kappa = %s, general type = %s' % (g, ('%.3f' % k) if k != float('-inf') else '-inf', k == 1 or abs(k - 1) < 1e-2))

print('Intended Bombieri-Lang needs dim X >= 1 (and smooth projective / resolution, geometrically irreducible).')
print('Also: the exact_numeric_verifier cannot decide a universal statement; any finite exact check is vacuous.')
assert round(k0) == 0 and closure == X
print('PROOF: dimension-0 counterexample to the statement as literally written.')
