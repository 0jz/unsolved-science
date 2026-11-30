"""Decide cyclicity of a Hardy polynomial with Gaussian-rational coefficients."""
from fractions import Fraction
import json
import sys

from z3 import Real, RealVal, SolverFor, sat, unsat


def rational(value):
    v = Fraction(value)
    return RealVal(f"{v.numerator}/{v.denominator}")


def decide(coefficients):
    """Coefficient order is increasing; each entry is [real part, imaginary part]."""
    if not coefficients:
        raise ValueError("supply at least the constant coefficient")
    coeff = [(Fraction(x), Fraction(y)) for x, y in coefficients] + [(0, 0)]
    solver = SolverFor("QF_NRA")
    monomials = {1: (RealVal(1), RealVal(0))}
    pr, pi = RealVal(0), RealVal(0)
    for n in range(1, len(coeff)):
        if n > 1:
            divisor = next((d for d in range(2, n) if n % d == 0), n)
            if divisor == n:
                x, y = Real(f"x{n}"), Real(f"y{n}")
                solver.add(x*x+y*y < n)
                monomials[n] = (x, y)
            else:
                x, y = monomials[divisor]
                u, v = monomials[n//divisor]
                monomials[n] = (x*u-y*v, x*v+y*u)
        x, y = monomials[n]
        a = rational(coeff[n-1][0]-coeff[n][0])
        b = rational(coeff[n-1][1]-coeff[n][1])
        pr, pi = pr+a*x-b*y, pi+a*y+b*x
    solver.add(pr == 0, pi == 0)
    answer = solver.check()
    if answer == unsat:
        return "cyclic"
    if answer == sat:
        return "noncyclic"
    raise RuntimeError(solver.reason_unknown())


def self_test():
    tests = [
        ([[1,0]], "cyclic"), ([[0,0]], "noncyclic"),
        ([["-1/3",0],[1,0]], "noncyclic"),
        ([["-1/2",0],[1,0]], "cyclic"),
        ([[0,-1],[1,0]], "cyclic"),
        ([[0,"-1/2"],[1,0]], "noncyclic"),
        ([[-1,0],[1,0],[1,0],[1,0]], "cyclic"),
        ([[1,0],[1,0]], "noncyclic"),
        ([["3/10",0],["-7/10",0],["-1/5",0]], "noncyclic"),
        ([["2/5",0],["-3/5",0],["-1/10",0]], "cyclic"),
    ]
    for coeff, expected in tests:
        actual = decide(coeff)
        if actual != expected:
            raise AssertionError((coeff, expected, actual))
    print(f"{len(tests)} exact cyclicity decisions passed, including disk boundaries and two primes.")


if __name__ == "__main__":
    if sys.argv[1:] == ["--self-test"]:
        self_test()
    else:
        print(decide(json.loads(sys.argv[1], parse_float=Fraction)))
