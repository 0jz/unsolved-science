#!/usr/bin/env python3
"""PHYS-0004: exponential sensitivity of the vacuum-decay lifetime to lambda(mu).

For a quartic potential V = -|lambda| phi^4 / 4 the Coleman bounce (Fubini
instanton) action is exact:

    S_E(lambda) = 8 pi^2 / (3 |lambda|) ,

and the decay rate per unit volume is Gamma ~ Lambda^4 exp(-S_E).  The lifetime
is therefore an exponential function of a coupling that is itself known only to
finite precision at the Planck scale (multi-loop running, m_t, alpha_s, and
unknown Planck-scale operators all enter lambda(M_Pl)).

This script quantifies the amplification: a relative error delta in lambda
changes the lifetime by

    tau(lambda) / tau(lambda(1+delta)) = exp( S_E(lambda) * delta / (1+delta) ) ,

so 1% in lambda moves the lifetime by exp(26) ~ 2e11 here, and 10% by exp(239)
~ 1e104.  No "exact bounce-action lifetime" can be quoted unless lambda(M_Pl)
is known to better than ln(10)/S_E ~ 0.09% -- many orders below the precision
of the multi-loop SM calculation.

Run:  python phys0004_lifetime_sensitivity.py [--json out.json]
"""
from __future__ import annotations

import argparse
import json
import math


def action(lam: float) -> float:
    """Tree-level (Fubini) bounce action 8 pi^2 / (3 |lambda|)."""
    return 8.0 * math.pi**2 / (3.0 * abs(lam))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--json", default="")
    args = ap.parse_args()
    out = {"problem_id": "PHYS-0004",
           "bounce_action": "S_E = 8 pi^2 / (3 |lambda|) (tree-level Fubini instanton)",
           "table": []}
    print(f"{'lambda':>10} {'S_E':>10} {'delta':>7} {'dS':>9} {'tau ratio':>14} {'log10':>8}")
    for lam in (-0.005, -0.010, -0.020):
        S = action(lam)
        for delta in (0.01, 0.05, 0.10):
            dS = S * delta / (1.0 + delta)
            log10_ratio = dS / math.log(10.0)
            row = {"lambda": lam, "S_E": S, "delta": delta, "dS": dS,
                   "log10_lifetime_ratio": log10_ratio}
            out["table"].append(row)
            print(f"{lam:>10.4f} {S:>10.1f} {delta:>7.2%} {dS:>9.1f} "
                  f"{'e^' + format(dS, '.1f'):>14} {log10_ratio:>8.1f}")
    # precision in lambda needed to pin the lifetime to a factor of 10
    out["lambda_precision_for_factor_10"] = {}
    for lam in (-0.005, -0.010, -0.020):
        need = math.log(10.0) / action(lam)
        out["lambda_precision_for_factor_10"][str(lam)] = need
        print(f"lambda = {lam}: need |dlambda/lambda| < {need:.2e} "
              f"({need * 100:.4f}%) for a lifetime known to a factor of 10")
    out["conclusion"] = ("the lifetime is exp(8 pi^2/(3|lambda|)); a 1% uncertainty in "
                         "lambda(M_Pl) already spans ~11 orders of magnitude and 10% spans "
                         "~104, so an 'exact' decay lifetime is not a well-posed target")
    if args.json:
        with open(args.json, "w", encoding="utf-8") as fh:
            json.dump(out, fh, indent=1)
        print(f"wrote {args.json}")


if __name__ == "__main__":
    main()
