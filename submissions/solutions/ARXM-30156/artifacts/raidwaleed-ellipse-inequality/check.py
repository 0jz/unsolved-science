#!/usr/bin/env python3
"""Reproducible regression evidence; the universal proof is in SOLUTION.md."""
from fractions import Fraction as F
from itertools import combinations
import json
import math
import random

SEED = 20261130


def rational_circle(t):
    if t is None:
        return F(-1), F(0)
    return (1-t*t)/(1+t*t), 2*t/(1+t*t)


def norm_sq(p):
    return p[0]*p[0]+p[1]*p[1]


def add(p, q):
    return p[0]+q[0], p[1]+q[1]


def run():
    rng = random.Random(SEED)
    exact = 0
    configurations = 0
    for case in range(2000):
        b = F(rng.randint(1, 100), rng.randint(1, 30))
        a = b+F(rng.randint(0, 200), rng.randint(1, 30))
        u = rational_circle(F(rng.randint(-100, 100), rng.randint(1, 50)))
        v = rational_circle(F(rng.randint(-100, 100), rng.randint(1, 50)))
        assert norm_sq(u) == norm_sq(v) == 1
        x, y = add(u, v)
        scaled = norm_sq((a*x, b*y))
        assert scaled-b*b*(x*x+y*y) == (a*a-b*b)*x*x >= 0
        exact += 1

    # Exact algebraic bounds for n=2,3,4,6; their normalized squared
    # thresholds are 0,1,2,3. These tests do not replace the general proof.
    exact_configuration_cases = 0
    for n, threshold in [(2, 0), (3, 1), (4, 2), (6, 3)]:
        for _ in range(100):
            ts = set()
            while len(ts) < n:
                ts.add(F(rng.randint(-500, 500), rng.randint(1, 40)))
            points = [rational_circle(t) for t in sorted(ts)]
            b, a = F(3, 5), F(11, 3)
            assert max(norm_sq(add(u, v)) for u, v in combinations(points, 2)) >= threshold
            physical = [(a*x, b*y) for x, y in points]
            assert max(norm_sq(add(u, v)) for u, v in combinations(physical, 2)) >= b*b*threshold
            exact_configuration_cases += 1

    # All-n numerical regression of the selected-gap construction, including
    # wraparound and highly eccentric ellipses. Float evidence is labeled.
    for _ in range(1000):
        n = rng.randint(2, 60)
        angles = sorted(rng.random()*2*math.pi for _ in range(n))
        b = 10**rng.uniform(-2, 2)
        a = b*10**rng.uniform(0, 3)
        gaps = [angles[(i+1) % n]-angles[i]+(2*math.pi if i == n-1 else 0) for i in range(n)]
        i = min(range(n), key=lambda k: gaps[k])
        j = (i+1) % n
        assert i != j
        assert gaps[i] <= 2*math.pi/n+1e-12
        x = math.cos(angles[i])+math.cos(angles[j])
        y = math.sin(angles[i])+math.sin(angles[j])
        rhs = 4*math.cos(math.pi/n)**2
        assert x*x+y*y >= rhs-1e-10
        assert (a*x)**2+(b*y)**2 >= b*b*rhs-1e-9*max(1, b*b)
        configurations += 1

    sharpness = 0
    for n in list(range(2, 65))+[97, 128]:
        pts = [(math.cos(2*math.pi*i/n), math.sin(2*math.pi*i/n)) for i in range(n)]
        maximum = max(norm_sq(add(u, v)) for u, v in combinations(pts, 2))
        assert abs(maximum-4*math.cos(math.pi/n)**2) < 1e-10
        sharpness += 1

    # Reject two tempting false strengthenings using exact rational witnesses.
    pts = [rational_circle(F(1)), rational_circle(F(101, 100)), rational_circle(F(-1))]
    physical = [(10*x, y) for x, y in pts]
    assert max(norm_sq(add(u, v)) for u, v in combinations(physical, 2)) < 100
    square = [(F(1), F(0)), (F(0), F(1)), (F(-1), F(0)), (F(0), F(-1))]
    assert max(norm_sq(add(u, v)) for u, v in combinations(square, 2)) == 2 < 8
    return {
        "seed": SEED,
        "exact_rational_transport_cases": exact,
        "exact_rational_configuration_cases": exact_configuration_cases,
        "floating_point_gap_regression_cases": configurations,
        "floating_point_normalized_sharpness_cases": sharpness,
        "false_strengthenings_rejected": ["major semiaxis in place of minor", "full minor-axis length used as semiaxis"],
        "status": "pass",
        "scope": "Regression evidence; SOLUTION.md proves the universal claims."
    }


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
