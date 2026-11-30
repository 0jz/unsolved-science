"""Exact symbolic checks for the proof of Hutník's closed-cut Problem 9.3."""

from z3 import And, Function, If, Implies, Not, Or, Q, RealSort, Reals, SolverFor, unsat


def prove(label, hypotheses, conclusion):
    """Refute the negation with exact linear real arithmetic and equality."""
    solver = SolverFor("QF_UFLRA")
    solver.add(*hypotheses, Not(conclusion))
    status = solver.check()
    if status != unsat:
        raise RuntimeError(f"{label}: expected unsat, got {status}")
    print(f"[PASS] {label}")


def verify():
    real = RealSort()
    S = Function("S", real, real, real)
    a, b, c, t, u, v, p, q, integral, transformed = Reals(
        "a b c t u v p q integral transformed"
    )
    def g(x):
        return S(a, x)

    # For a nonempty transformed cut, t is the minimum preimage of u.
    # These are the pointwise instances of monotonicity and minimality.
    prove(
        "closed cuts agree at the least preimage",
        [g(t) == u, Implies(t <= v, g(t) <= g(v)),
         Implies(v < t, g(v) <= g(t)), Implies(v < t, g(v) != u)],
        (u <= g(v)) == (t <= v),
    )
    prove(
        "upper bound at a nonempty transformed cut",
        [u == g(t), S(g(t), p) == g(S(t, p)),
         g(S(t, p)) <= g(integral)],
        S(u, p) <= g(integral),
    )
    prove("upper bound at an empty cut", [S(u, 0) == 0, 0 <= g(integral)],
          S(u, 0) <= g(integral))
    prove(
        "reverse bound at each original threshold",
        [p <= q, Implies(p <= q, S(g(t), p) <= S(g(t), q)),
         S(g(t), p) == g(S(t, p)), S(g(t), q) <= transformed],
        g(S(t, p)) <= transformed,
    )

    singleton_term = S(t, If(t <= 0, 1, If(t <= b, c, 0)))
    singleton_assumptions = [
        t >= 0, b >= 0, S(t, 0) == 0, S(0, 1) == 0, S(b, c) >= 0,
        Implies(t <= b, S(t, c) <= S(b, c)),
    ]
    prove("singleton integral upper bound", singleton_assumptions,
          singleton_term <= S(b, c))
    prove("singleton integral attained at its height",
          [b >= 0, S(0, 1) == 0, S(0, c) == 0],
          S(b, If(b <= 0, 1, c)) == S(b, c))
    prove("singleton test forces associativity",
          [integral == S(b, c), transformed == S(g(b), c),
           transformed == g(integral)], S(g(b), c) == g(S(b, c)))

    # p is 1 precisely when the cut is nonempty or full, respectively.
    extremum_assumptions = [
        Or(p == 0, p == 1), S(t, 0) == 0, S(t, 1) == t, integral >= 0,
    ]
    prove("extremal capacity term bounded by the range extremum",
          [*extremum_assumptions, Implies(p == 1, t <= integral)],
          S(t, p) <= integral)
    prove("nonempty cut at each value of the function",
          [S(v, 1) == v, S(v, 1) <= integral], v <= integral)
    prove("full cut at the infimum attains it",
          [S(integral, 1) == integral, S(integral, 1) <= transformed],
          integral <= transformed)

    x, y, z = Reals("x y z")
    domain = [And(0 <= w, w <= 1) for w in (x, y, z)]

    def lukasiewicz(left, right):
        return If(left + right >= 1, left + right - 1, 0)

    prove("Łukasiewicz has a two-sided unit and maps into the interval", domain,
          And(lukasiewicz(x, 1) == x, lukasiewicz(1, x) == x,
              0 <= lukasiewicz(x, y), lukasiewicz(x, y) <= 1))
    prove("Łukasiewicz is monotone in both coordinates", [*domain, x <= y],
          And(lukasiewicz(x, z) <= lukasiewicz(y, z),
              lukasiewicz(z, x) <= lukasiewicz(z, y)))
    prove("Łukasiewicz associativity on the whole unit cube", domain,
          lukasiewicz(lukasiewicz(x, y), z) == lukasiewicz(x, lukasiewicz(y, z)))
    half = Q(1, 2)
    prove("Łukasiewicz differs from minimum and product at one half", [],
          And(lukasiewicz(half, half) != half,
              lukasiewicz(half, half) != half * half))


if __name__ == "__main__":
    verify()
