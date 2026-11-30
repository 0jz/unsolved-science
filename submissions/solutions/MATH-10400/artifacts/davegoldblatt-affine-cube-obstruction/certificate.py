"""Four affine integer cubes cannot give a linear parametrization meeting 4 or 5 modulo nine

Suppose the cubic and quadratic coefficients of F(T)=Σ(a_i T+b_i)^3 vanish, with four summands and at least one nonzero slope. Divide all slopes by their common positive gcd; both cancellation equations Σa_i³=Σa_i²b_i=0 persist. If some F(t) is 4 or 5 modulo 9, all four summand values at t are congruent to the same nonzero residue modulo 3: cubes modulo 9 are 0 and ±1, and only four equal signs give ±4. Shift the constants to c_i=a_i t+b_i using the original slopes before normalization; then Σa_i²c_i=0 also holds for the normalized slopes. Reducing modulo 3 forces the number of slopes prime to 3 to be a multiple of three. On the other hand Σa_i³=0 modulo 9 requires equally many +1 and −1 cube residues, so that number is even. Among one through four it cannot be both. This rules out the entire nonconstant-slope affine-linear ansatz for the hard residue classes, without excluding higher-degree parametrizations or individual representations.

The familiar identity (T−1)³+(T+1)³+(−T)³+(−T)³=6T illustrates the permitted classes. The cited treatment describes Dem’janenko's constructions and the distinction between the admissible residue classes for those results.

Proof.lean verifies both modular obstructions by kernel enumeration and the shifted-coefficient identity for arbitrary integers. The normalization and their combination are proved above.

Run with Python 3.10 or later.
"""

from itertools import product
slopes=[a for a in product(range(9),repeat=4) if any(x%3 for x in a) and sum(x**3 for x in a)%9==0]
for a in slopes:
    assert sum(x%3!=0 for x in a) in (2,4)
    for c in product((1,2),repeat=4):
        if len(set(c))==1:assert sum(x*x*y for x,y in zip(a,c))%3!=0
for t in range(-100,101):
    assert (t-1)**3+(t+1)**3+2*(-t)**3==6*t
assert 4==1**3+1**3+1**3+1**3
print(len(slopes),"primitive-mod-3 slope classes after leading cancellation; all obstructed.")
