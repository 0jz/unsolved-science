"""Check a detection threshold and a finite-follow-up zero-event bound."""
from decimal import Decimal, localcontext

threshold = 10**12 // 100000
assert threshold == 10**7
assert [residual < threshold for residual in (0, 10**6)] == [True, True]
with localcontext() as ctx:
    ctx.prec = 50
    upper = 1 - (Decimal("0.05").ln() / 30).exp()
    assert round(upper, 4) == Decimal("0.0950")
    print(upper)
