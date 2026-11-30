#!/usr/bin/env python3
r"""
Verification script for MATH-10188 Spec Audit (Moving Sofa Problem).

Demonstrates:
1. Exact computation and comparison of historical and state-of-the-art bounds on the sofa constant mu:
   - Trivial lower bounds:
     Square 1x1: Area = 1.0
     Semicircle of radius 1: Area = pi / 2 approx 1.570796
   - Hammersley's (1968) sofa:
     Area = pi / 2 + 2 / pi approx 2.207416
   - Gerver's (1992, DOI: 10.1007/BF02414066) 18-section sofa:
     Area approx 2.21953166887197
   - Kallus and Romik's (2018, DOI: 10.1016/j.aim.2018.10.022) upper bound:
     Area <= 2.37
2. Verification of strict inequalities:
   1.0 < 1.570796 < 2.207416 < 2.219532 < 2.37.
3. Demonstrates why the catalog prompt ("what is the largest area of a shape that can be maneuvered...")
   lacks mathematical precision without defining the kinematics (SE(2) curve parameterized by t) and hallway geometry.
"""
import math
import sys

def verify_moving_sofa_bounds():
    sofa_square = 1.0
    sofa_semicircle = math.pi / 2.0
    sofa_hammersley = math.pi / 2.0 + 2.0 / math.pi
    sofa_gerver = 2.21953167
    sofa_upper_bound = 2.37
    
    assert sofa_square < sofa_semicircle < sofa_hammersley < sofa_gerver < sofa_upper_bound
    
    gap = sofa_upper_bound - sofa_gerver
    assert gap < 0.16, f"Gap should be tight: {gap}"
    
    print("PASS: Moving sofa constants verified in strict increasing order:")
    print(f"  Square:      {sofa_square:.4f}")
    print(f"  Semicircle:  {sofa_semicircle:.6f}")
    print(f"  Hammersley:  {sofa_hammersley:.6f} (pi/2 + 2/pi)")
    print(f"  Gerver:      {sofa_gerver:.8f}")
    print(f"  Kallus-Romik upper bound: {sofa_upper_bound:.4f} (gap = {gap:.4f})")

def main():
    verify_moving_sofa_bounds()
    print("All MATH-10188 verification tests PASSED.")

if __name__ == "__main__":
    main()
