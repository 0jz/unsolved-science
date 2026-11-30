"""Exact checks for the fixed-point transfer and real discontinuity witness."""

import z3


def prove(name, claim, *, assumptions=(), logic=None):
    solver = z3.SolverFor(logic) if logic else z3.Solver()
    solver.set(timeout=10_000)
    solver.add(*assumptions, z3.Not(claim))
    result = solver.check()
    if result != z3.unsat:
        raise RuntimeError(f"{name}: expected unsat, got {result}")
    print(f"[PASS] {name}")


def check_fixed_point_transfer():
    point = z3.DeclareSort("Point")
    transform = z3.Function("T", point, point)
    fixed, x = z3.Consts("p x", point)
    # Banach's contraction principle supplies these facts for the second iterate.
    banach_witness = (
        transform(transform(fixed)) == fixed,
        z3.ForAll(x, z3.Implies(transform(transform(x)) == x, x == fixed)),
    )
    prove(
        "the unique fixed point of T² is the unique fixed point of T",
        z3.And(
            transform(fixed) == fixed,
            z3.ForAll(x, z3.Implies(transform(x) == x, x == fixed)),
        ),
        assumptions=banach_witness,
    )


def jump(x):
    return z3.If(z3.And(0 < x, x < 1), 1, 0)


def absolute(x):
    return z3.If(x < 0, -x, x)


def check_real_witness():
    x, y, delta = z3.Reals("x y delta")
    zero = z3.RealVal(0)
    half = z3.RealVal("1/2")
    nearby = z3.If(delta / 2 < half, delta / 2, half)

    prove("T fixes zero", jump(zero) == 0, logic="QF_LRA")
    prove(
        "T² is identically zero on the real line",
        jump(jump(x)) == 0,
        logic="QF_LRA",
    )
    prove(
        "the square contractive inequality holds for every pair with q = 0",
        z3.And(zero < 1, absolute(jump(jump(x)) - jump(jump(y))) <= zero * absolute(x - y)),
        logic="QF_LRA",
    )
    prove(
        "every positive radius contains a witness to discontinuity at zero",
        z3.Implies(
            delta > 0,
            z3.And(absolute(nearby) < delta, absolute(jump(nearby) - jump(zero)) == 1),
        ),
        logic="QF_LRA",
    )


if __name__ == "__main__":
    check_fixed_point_transfer()
    check_real_witness()
