"""Reproduce the constructed contrasts and exact one-sided binomial formula."""
from decimal import Decimal, localcontext
from fractions import Fraction

retention = Fraction(23, 25)
assert retention - Fraction(3, 10) == Fraction(31, 50)
assert retention - Fraction(17, 20) == Fraction(7, 100)
assert retention ** 4 == Fraction(279841, 390625)
with localcontext() as ctx:
    ctx.prec = 50
    upper = 1 - (Decimal("0.05").ln() / 300).exp()
    assert round(upper, 5) == Decimal("0.00994")
    print("One-sided upper probability for 0/300:", upper)
