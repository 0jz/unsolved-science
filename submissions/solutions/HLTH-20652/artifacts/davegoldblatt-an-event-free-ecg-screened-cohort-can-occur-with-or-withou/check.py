"""Reproduce the Poisson zero-event illustration with decimal arithmetic."""
from decimal import Decimal, ROUND_CEILING, localcontext
from fractions import Fraction

with localcontext() as ctx:
    ctx.prec = 50
    expected, halved = [Decimal(50000) * rate / 100000 for rate in (2, 1)]
    assert expected == 1 and halved == Decimal("0.5")
    assert round((-expected).exp(), 4) == Decimal("0.3679")
    assert round((-halved).exp(), 4) == Decimal("0.6065")
    years = -Decimal("0.05").ln() * 100000
    assert years.to_integral_value(rounding=ROUND_CEILING) == 299574
assert Fraction(50000, 300000 + 50000) == Fraction(1, 7)
print("Exposure threshold:", 299574, "athlete-years")
