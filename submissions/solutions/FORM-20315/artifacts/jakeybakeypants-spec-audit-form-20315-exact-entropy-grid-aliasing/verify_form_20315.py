from fractions import Fraction as F
from math import prod

# Dimensionless heat-flux balance law: u_t + q_x = 0,
# q_t + (u + u**3)_x = S(q).
# Convex mathematical entropy eta = u**2/2 + u**4/4 + q**2/2
# has entropy flux q*(u + u**3), so eta_t + flux_x = q*S(q).
# Admissibility requires this production to be nonpositive.

nodes = tuple(F(k, 4) for k in range(-4, 5))
squared_nodes = sorted({q*q for q in nodes})
witness = F(1, 3)

def p(q):
    return prod(q*q - r for r in squared_nodes)

scale = p(witness)
assert scale != 0

def source_good(q):
    return -q

def source_bad(q):
    return -q * (1 - 2 * (p(q) / scale)**2)

for q in nodes:
    assert source_bad(q) == source_good(q)
    assert q * source_bad(q) == -q*q <= 0

good = witness * source_good(witness)
bad = witness * source_bad(witness)
assert good == -F(1, 9) and bad == F(1, 9)
print(f'Exact node checks: {len(nodes)}/{len(nodes)} source matches and nonpositive entropy productions')
print(f'Interior q={witness}: admissible production={good}; candidate production={bad}')
print(f'Exact off-grid production gap: {bad - good}')
