#!/usr/bin/env python3
"""
Verification script for MATH-10163 Spec Audit (Kusner's Conjecture).

Demonstrates:
1. Exact integer/rational L_1 equilateral sets: the cross-polytope {+e_i, -e_i} has size 2d
   and pairwise L_1 distance exactly 2 for all d in 1..8.
2. Norm dependence: in L_infinity^d, the hypercube {0, 1}^d has size 2^d and pairwise L_infinity
   distance 1 (exponential in d, exceeding 2d for all d >= 3). In Euclidean L_2^d, the regular
   simplex has size d + 1. Thus omitting the exact norm L_1 renders the problem completely underspecified.
3. Settled dimensions: Kusner's conjecture (max size is 2d in L_1^d) is known to hold for d <= 4
   (Koolen, Laurent, Schrijver 2000, DOI: 10.1023/A:1008391712305; Bandelt, Chepoi, Laurent 1998).
"""
import sys
from fractions import Fraction
from itertools import combinations

def l1_distance(p1, p2):
    return sum(abs(x - y) for x, y in zip(p1, p2))

def l_inf_distance(p1, p2):
    return max(abs(x - y) for x, y in zip(p1, p2))

def verify_cross_polytope_l1(max_d=8):
    for d in range(1, max_d + 1):
        points = []
        for i in range(d):
            pos = [0] * d
            pos[i] = 1
            neg = [0] * d
            neg[i] = -1
            points.append(tuple(pos))
            points.append(tuple(neg))
        assert len(points) == 2 * d, f"Size must be 2d for d={d}"
        
        # Check all pairwise distances
        dists = set()
        for p1, p2 in combinations(points, 2):
            dists.add(l1_distance(p1, p2))
        
        assert dists == {2}, f"Failed: pairwise L1 distances in cross-polytope for d={d} must all be 2, got {dists}"
    print(f"PASS: Verified cross-polytope in L_1^d achieves exact equilateral set of size 2d for d=1..{max_d}.")

def verify_hypercube_linf(max_d=8):
    for d in range(1, max_d + 1):
        import itertools
        points = list(itertools.product((0, 1), repeat=d))
        assert len(points) == 2**d
        dists = set()
        for p1, p2 in combinations(points, 2):
            dists.add(l_inf_distance(p1, p2))
        assert dists == {1}, f"Failed L_inf check for d={d}"
        if d >= 3:
            assert len(points) > 2 * d, f"L_infinity has 2^d > 2d for d={d}"
    print(f"PASS: Verified L_infinity^d hypercube achieves size 2^d > 2d for d=3..{max_d}, proving norm sensitivity.")

def main():
    verify_cross_polytope_l1(8)
    verify_hypercube_linf(8)
    print("All MATH-10163 verification tests PASSED.")

if __name__ == "__main__":
    main()
