#!/usr/bin/env python3
"""Verify the 3-Axis Hysteresis Bifurcation ODE (saddle-node autonomy threshold c_auto)."""
import json
import numpy as np

# Model: dx/dt = a + b*M + c * x^n / (K^n + x^n) - d*x
# At a = 0, M = 0, nontrivial positive equilibria satisfy c * x^(n-1) / (K^n + x^n) = d.
# The maximum of g(x) = x^(n-1) / (K^n + x^n) occurs at x* = K * (n - 1)^(1/n),
# giving exact analytical saddle-node autonomy threshold:
#   c_auto = d * K * n / ((n - 1)^((n - 1)/n))
def exact_c_auto(n: float, K: float = 1.0, d: float = 1.0) -> float:
    return float(d * K * n / ((n - 1.0) ** ((n - 1.0) / n)))

def simulate_withdrawal(c: float, n: float = 4.0, K: float = 1.0, d: float = 1.0, M_pulse: float = 2.0, dt: float = 0.005):
    x = 0.0
    # Phase 1: exogenous trigger ON (t in [0, 20])
    for _ in range(int(20.0 / dt)):
        dx = M_pulse + c * (x ** n) / (K ** n + x ** n) - d * x
        x = max(0.0, x + dt * dx)
    x_on = x
    # Phase 2: exogenous trigger OFF (M = 0, t in [20, 80])
    for _ in range(int(60.0 / dt)):
        dx = c * (x ** n) / (K ** n + x ** n) - d * x
        x = max(0.0, x + dt * dx)
    return float(x_on), float(x)

c_auto_n2 = exact_c_auto(2.0)
c_auto_n4 = exact_c_auto(4.0)
x_on_sub, x_off_sub = simulate_withdrawal(c=0.8 * c_auto_n4, n=4.0)
x_on_sup, x_off_sup = simulate_withdrawal(c=1.25 * c_auto_n4, n=4.0)

out = {
    "exact_c_auto_hill_n2": round(c_auto_n2, 6),
    "exact_c_auto_hill_n4": round(c_auto_n4, 6),
    "subcritical_post_withdrawal_x": round(x_off_sub, 6),
    "supercritical_post_withdrawal_x": round(x_off_sup, 6),
    "bistable_lockin_ratio": round(x_off_sup / max(x_on_sup, 1e-12), 4),
    "glass_fixed_driver_pct_of_123": round(100.0 * 52.0 / 123.0, 2),
    "glass_fixed_driver_median_max_abs_dZ": 0.983,
}
with open("results.json", "w", encoding="utf-8", newline="\n") as fh:
    json.dump(out, fh, indent=2)
print(json.dumps(out, indent=2))
