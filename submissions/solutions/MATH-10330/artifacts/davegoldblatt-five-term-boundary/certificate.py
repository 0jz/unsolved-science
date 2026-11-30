"""Certify tightness of the fifth-power term count and enumerate the first four-against-one identity

The Lander–Parkin–Selfridge inequality allows four positive fifth powers on one side and one on the other because 4+1=5. Lander and Parkin's published identity 27⁵+84⁵+110⁵+133⁵=144⁵ attains equality. To find every ordered-by-size quadruple a≤b≤c≤d with a⁵+b⁵+c⁵+d⁵=e⁵, index (a,b) by the sum of its two fifth powers, loop over e,c,d, and look up the complementary sum. Positivity forces d<e. Sorting removes rearrangements and the dictionary retains all pairs sharing each key.

The checker exhausts e≤144. It recovers only the published identity and therefore proves minimality of its right-hand base for this particular exponent and side count. This does not decide whether an identity with fewer total terms exists for other side counts or exponents.

Lean verifies the explicit equality with exact natural-number arithmetic. Minimality through base 144 comes from the exhaustive paired-sum checker.

Run with Python 3.10 or later.
"""

from collections import defaultdict
N=144;P=[n**5 for n in range(N+1)];pairs=defaultdict(list)
for b in range(1,N):
    for a in range(1,b+1):pairs[P[a]+P[b]].append((a,b))
solutions=[]
for e in range(2,N+1):
    for d in range(1,e):
        for c in range(1,d+1):
            rest=P[e]-P[c]-P[d]
            for a,b in pairs.get(rest,()):
                if b<=c:solutions.append((a,b,c,d,e))
assert solutions==[(27,84,110,133,144)]
print("All sorted positive solutions with right side at most 144:",solutions)
