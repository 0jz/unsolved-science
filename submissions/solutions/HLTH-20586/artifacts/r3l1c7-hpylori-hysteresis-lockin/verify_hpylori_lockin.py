#!/usr/bin/env python3
"""Verify H. pylori post-eradication gastric atrophy hysteresis vs VacA-TRPML1 false-sterility bounds."""
import json
import numpy as np

# Model: reversible mucosal atrophy (c < c_auto) vs epigenetically locked-in metaplasia (c > c_auto)
n, K, d = 4.0, 1.0, 1.0
c_auto = float(d * K * n / ((n - 1.0) ** ((n - 1.0) / n)))

def integrate(c_val: float, M_init: float = 2.0, M_post: float = 0.0, dt: float = 0.005):
    x = 0.0
    for _ in range(int(20.0 / dt)):
        x = max(0.0, x + dt * (M_init + c_val * (x ** n) / (K ** n + x ** n) - d * x))
    for _ in range(int(60.0 / dt)):
        x = max(0.0, x + dt * (M_post + c_val * (x ** n) / (K ** n + x ** n) - d * x))
    return float(x)

x_reversible = integrate(0.75 * c_auto, M_post=0.0)
x_locked_in = integrate(1.30 * c_auto, M_post=0.0)
x_occult_vacuole = integrate(0.75 * c_auto, M_post=0.85)  # intracellular VacA-TRPML1 persistence despite eradication

# Eq 3 false sterility when 71% retain intracellular VacA-TRPML1 vacuoles (q = 0.71) with low luminal biopsy sensitivity (s_comp = 0.05)
p_false_sterile_biopsy = 1.0 - 0.71 * 0.05

out = {
    "c_auto_saddle_node_threshold": round(c_auto, 6),
    "subcritical_eradicated_attractor_x": round(x_reversible, 6),
    "supercritical_epigenetic_lockin_x": round(x_locked_in, 6),
    "subcritical_with_occult_persistence_x": round(x_occult_vacuole, 6),
    "vaca_trpml1_biopsy_false_sterility_prob": round(float(p_false_sterile_biopsy), 4),
}
with open("results.json", "w", encoding="utf-8", newline="\n") as fh:
    json.dump(out, fh, indent=2)
print(json.dumps(out, indent=2))
