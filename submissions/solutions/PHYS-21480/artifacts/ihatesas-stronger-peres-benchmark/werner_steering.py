#!/usr/bin/env python3
"""Exact thresholds for the two-qubit Werner state, the calibration baseline for
PHYS-21480 (negativity and steering / stronger Peres conjecture).

rho_p = p |Phi+><Phi+| + (1-p) I/4,  |Phi+> = (|00> + |11>)/sqrt(2).

Known exact results:
  entangled (NPT)                iff p > 1/3
  steerable (projective, Alice)  iff p > 1/2      (Wiseman et al. 2007)
  violates CHSH                  iff p > 1/sqrt(2)
  negativity N = (||rho^{T_A}||_1 - 1)/2 = (3p - 1)/2 for p > 1/3, else 0.

So the interval 1/3 < p <= 1/2 is entangled with N > 0 but not steerable, and
Pusey's conjecture (steering violation requires negativity) holds here.  The
Moroder et al. counterexample (PRL 113, 050404) is a PPT state, N = 0, that
still violates a steering inequality, which is why the conjecture is dead.
"""
from fractions import Fraction

import sympy as sp


def negativity(p):
    return sp.Rational(3, 2) * p - sp.Rational(1, 2)


if __name__ == "__main__":
    p = sp.symbols("p", real=True)
    print("Werner state thresholds (exact):")
    print("  entangled      p >", sp.Rational(1, 3), "=", float(Fraction(1, 3)))
    print("  steerable      p >", sp.Rational(1, 2), "=", float(Fraction(1, 2)))
    print("  CHSH           p > 1/sqrt2 =", float(1 / sp.sqrt(2)))
    print()
    for val in (sp.Rational(1, 3), sp.Rational(2, 5), sp.Rational(1, 2),
                sp.Rational(7, 10), sp.Rational(3, 4)):
        n = negativity(val)
        status = []
        status.append("entangled" if val > sp.Rational(1, 3) else "separable")
        status.append("steerable" if val > sp.Rational(1, 2) else "not steerable")
        status.append("CHSH" if val > 1 / sp.sqrt(2) else "no CHSH")
        print(f"  p={val}  N={n}  {' / '.join(status)}")
    print()
    print("Counterexample to check (Moroder et al. 2014, arXiv:1405.0262):")
    print("  a PPT bound-entangled state with N=0 that violates a steering")
    print("  inequality, i.e. has no local hidden state model.")
