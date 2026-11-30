"""Exact, finite dual and primal certificates for the random grid-size law."""
from fractions import Fraction as Q


def worst_alias(p, s):
    """After the cutoff, total alias probability ≤ 1 bounds every frequency."""
    m = min(p)
    best, ell = Q(0), m
    while best == 0 or best * ell ** (2*s) <= 1:
        alias = sum(mass for n, mass in p.items() if ell % n == 0)
        best = max(best, alias / ell ** (2*s))
        ell += 1
    return best


def optimizer(m, s, budget):
    n_values = range(m, 2*m + 1)
    weights = {n: n ** (2*s) for n in n_values}
    z = sum(weights[n] for n in range(m+1, 2*m+1))
    dual = [Q(1, z)]
    for r in range(m+1, 2*m+1):
        moment = sum((r-i) * weights[i] for i in range(m, r))
        dual.append((r - budget) / moment)
    t = max(dual)
    p, remaining = {}, Q(1)
    for n in n_values:
        cap = t * weights[n]
        if n == 2*m:
            cap -= p[m]
        p[n] = min(remaining, cap)
        remaining -= p[n]
    assert remaining == 0 and min(p.values()) >= 0
    assert sum(n * mass for n, mass in p.items()) <= budget
    return t, p


if __name__ == "__main__":
    comparisons = 0
    for m in range(1, 10):
        for s in (1, 2, 3):
            uniform = {n: Q(1, m+1) for n in range(m, 2*m+1)}
            assert worst_alias(uniform, s) == Q(1, (m+1) * m ** (2*s))
            for quarter in range(4*m+1):
                budget = m + Q(quarter, 4)
                t, p = optimizer(m, s, budget)
                assert worst_alias(p, s) == t
                comparisons += 1
    print(f"Verified 27 uniform laws and {comparisons} budget-constrained optimizers.")
