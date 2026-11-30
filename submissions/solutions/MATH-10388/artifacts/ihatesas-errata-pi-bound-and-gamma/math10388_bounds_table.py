#!/usr/bin/env python3
"""Corrected bounds table for MATH-10388 (errata artifact).

Sources (checked 2026-11-30):
  Salikhov 2008/2010           mu(pi) <= 7.606308
  Zeilberger & Zudilin 2020    mu(pi) <= 7.103205334137   (arXiv:1912.06345)
  Bai 2026                     mu(pi) <  7.101862832357   (arXiv:2609.11276)
  Rhin & Viola 2001            mu(zeta(3)) <= 5.513891
  Leibtag et al. 2026          mu(zeta(3)) <= 5.4197       (via MathWorld)
  Euler continued fraction     mu(e) = 2
  gamma                        irrationality open -> mu undefined
"""
from decimal import Decimal, getcontext
getcontext().prec = 60

BOUNDS = [
    ("pi", "7.606308", "Salikhov 2010 (previous record)"),
    ("pi", "7.103205334137", "Zeilberger-Zudilin 2020"),
    ("pi", "7.101862832357", "Bai 2026 (current best)"),
    ("zeta(3)", "5.513891", "Rhin-Viola 2001"),
    ("zeta(3)", "5.4197", "Leibtag et al. 2026"),
    ("e", "2", "Euler continued fraction [2;1,2,1,1,4,...]"),
    ("gamma", "undefined", "irrationality of Euler-Mascheroni gamma is open"),
]
for c, b, src in BOUNDS:
    print(f"{c:<8} mu <= {b:<18} {src}")

PI = Decimal("3.14159265358979323846264338327950288419716939937510")
E = Decimal("2.71828182845904523536028747135266249775724709369995")


def convergents(x, n=12):
    out, pm2, pm1, qm2, qm1 = [], 0, 1, 1, 0
    frac = x
    for _ in range(n):
        ai = int(frac)
        p = ai * pm1 + pm2
        q = ai * qm1 + qm2
        out.append((p, q))
        pm2, pm1 = pm1, p
        qm2, qm1 = qm1, q
        frac = 1 / (frac - ai)
    return out


print("\nlocal exponents from convergents (q*|x-p/q|):")
for name, x in (("pi", PI), ("e", E)):
    for p, q in convergents(x)[-3:]:
        err = abs(x - Decimal(p) / Decimal(q))
        qerr = Decimal(q) * err
        mu = 1 + float(-Decimal(qerr).log10() / Decimal(q).log10())
        print(f"  {name}: p/q={p}/{q} q={q} q*err={qerr:.3e} mu_est={mu:.3f}")
