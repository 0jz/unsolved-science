#!/usr/bin/env python3
"""Cross-check: filter survivors must be a superset of the true solutions,
and the exact stage must return exactly the true solution set."""
import json
import math

import brocard_filter as bf

BOUND = 5000
PRIMES = 10

solutions = []
f = 1
for n in range(1, BOUND + 1):
    f *= n
    r = math.isqrt(f + 1)
    if r * r == f + 1:
        solutions.append(n)

rep = bf.screen(BOUND, PRIMES, verbose=False)
survivors = rep["survivors_after_filter"]
exact = rep["solutions_found"]
out = {
    "bound": BOUND,
    "primes": PRIMES,
    "brute_force_solutions": solutions,
    "filter_survivors": survivors,
    "filter_survivors_are_superset": set(solutions) <= set(survivors),
    "exact_stage_solutions": exact,
    "exact_stage_matches_brute_force": exact == solutions,
    "false_survivors_removed_exactly": [s for s in survivors if s not in solutions],
}
print(json.dumps(out, indent=1))
