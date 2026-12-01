from fractions import Fraction as F
from math import isqrt

# Known rigorous upper bound (Nagata/Biran/Ein-Lazarsfeld volume bound), for ANY r points on a smooth surface:
#   eps(p_1..p_r; X, L) <= sqrt(L^2 / r)
# Check 1: the statement says 'degree d' and claims eps = d / sqrt(r).
# With d = L^2 (the standard meaning of the degree of L on a surface) the claim exceeds the bound for every d > 1.
# Compare squares exactly: claim^2 = d^2/r, bound^2 = d/r.
print('=== Check 1: claimed value d/sqrt(r) vs rigorous bound sqrt(L^2/r), d = L^2 ===')
bad = 0
total = 0
for k in range(2, 11):          # X = P^2, L = O(k), d = L^2 = k^2
    d = k * k
    for r in (10, 16, 25, 100, 1000, 10**6):
        total += 1
        claim_sq = F(d * d, r)
        bound_sq = F(d, r)
        if claim_sq > bound_sq:
            bad += 1
print(f'(k,r) cases on P^2, L=O(k), d=k^2: {total}; claim violates the upper bound in {bad}')
k, r = 2, 100
print(f'Example: P^2, L=O(2), d=4, r=100: claimed eps = 4/10 = 0.4; rigorous bound sqrt(4/100) = 0.2')
print('Claimed value is exactly sqrt(d) times too large, so it is false for every d>1, every r.')

# Check 2: statement does not say 'very general' points. Take X=P^2, L=O(1), d=L^2=1, all r points on one line C.
# Seshadri bound: eps <= (L.C) / sum_i mult_{p_i}(C) = 1/r. The claimed value is 1/sqrt(r).
print()
print('=== Check 2: r collinear points on P^2, L=O(1) (d=1, so d/sqrt(r)=1/sqrt(r)) ===')
viol = 0
for r in range(2, 200001):
    # 1/r < 1/sqrt(r)  <=>  1/r^2 < 1/r  (compare squares exactly)
    if F(1, r * r) < F(1, r):
        viol += 1
print(f'r in [2, 200000]: collinear-point bound 1/r is strictly below claimed 1/sqrt(r) for {viol} of 199999 values')
print('So the statement as written (arbitrary points p_1..p_r) fails for ALL large r, not just small r.')

# Check 3: irrational targets vs the declared exact_numeric_verifier.
irr = sum(1 for r in range(2, 1000) if isqrt(r) ** 2 != r)
print()
print(f'=== Check 3: for {irr} of 998 values r in [2,999], sqrt(r) is irrational; a zero-approximation numeric verifier cannot certify eps = d/sqrt(r) on any single instance, and a universal claim over all (X,L) is not finitely checkable ===')
assert bad == total and viol == 199999
print('LOOPHOLE CONFIRMED')
