"""Convert concentrations and evaluate illustrative decay-time bounds."""
from decimal import Decimal, localcontext

with localcontext() as ctx:
    ctx.prec = 50
    baseline = Decimal("0.1") * 1000000
    slow_fold, fast_fold = baseline / 10, baseline / 5
    assert (slow_fold, fast_fold) == (10000, 20000)
    durations = [Decimal(90) * Decimal(2).ln() / fast_fold.ln(),
                 Decimal(120) * Decimal(2).ln() / slow_fold.ln()]
    assert [round(d, 1) for d in durations] == [Decimal("6.3"), Decimal("9.0")]
    print(*durations)
