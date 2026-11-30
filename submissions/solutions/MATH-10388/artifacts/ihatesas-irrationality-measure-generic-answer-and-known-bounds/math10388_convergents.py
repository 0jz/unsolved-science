#!/usr/bin/env python3
"""MATH-10388: how well are specific constants approximated? Continued
fraction convergents give q*|x - p/q|, whose decay rate is the irrationality
measure. Computed with Decimal at 60 digits for pi and e."""
from decimal import Decimal, getcontext
getcontext().prec = 60

# 50 digits of pi and e
PI = Decimal("3.14159265358979323846264338327950288419716939937510")
E = Decimal("2.71828182845904523536028747135266249775724709369995")


def cf_convergents(x, n=12):
    a, p0, p1, q0, q1 = [], 0, 1, 1, 0
    frac = x
    for _ in range(n):
        ai = int(frac)
        a.append(ai)
        p0, p1 = p1, ai * p1 + p0
        q0, q1 = q1, ai * q1 + q0
        frac = 1 / (frac - ai)
    # rebuild with the standard recurrence to return (p, q) pairs
    out, pm2, pm1, qm2, qm1 = [], 0, 1, 1, 0
    for ai in a:
        p = ai * pm1 + pm2
        q = ai * qm1 + qm2
        out.append((p, q))
        pm2, pm1 = pm1, p
        qm2, qm1 = qm1, q
    return a, out


for name, x in (("pi", PI), ("e", E)):
    a, conv = cf_convergents(x)
    print(f"{name}: partial quotients {a}")
    for p, q in conv[-6:]:
        err = abs(x - Decimal(p) / Decimal(q))
        qerr = Decimal(q) * err
        mu = 1 + float(-Decimal(qerr).log10() / Decimal(q).log10())
        print(f"  p/q = {p}/{q}  |x-p/q| = {err:.3e}  q*|x-p/q| = {qerr:.3e}  "
              f"mu_est = {mu:.3f}")
    print()
