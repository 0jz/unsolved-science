"""A rotation-orbit certificate gives the exact shortest four-symbol superpermutation length 33

Take first occurrences of the 24 different permutations in starting-position order. A gap of one forces a cyclic left shift, hence stays inside one of six rotation orbits. Visiting all six requires at least five gaps of at least two, yielding length at least 4+23+5=32. Equality forces exactly five two-step orbit changes and six uninterrupted runs, each of four rotations. If a run starts abcd it finishes dabc. A new permutation with overlap two must begin bc, and the only continuation outside the old orbit is bcad. The induced map abcd→bcad has period three and fixes its last symbol, so length 32 cannot visit six orbits. The upper bound explicitly realizes 33. This gives a short independent certificate of the known four-symbol value, without claiming a general formula.

Proof.lean verifies every permutation occurs contiguously in the 33-symbol witness and proves the orbit-change map has period dividing three. The run-count lower bound is proved above.

Run with Python 3.10 or later.
"""

from itertools import permutations
words={''.join(v) for v in permutations('1234')}
for w in words:
    seen=[];u=w
    for _ in range(3):
        seen.append(u);a,b,c,d=u;u=b+c+a+d
    assert u==w and len(set(seen))==3
def glue(a,b):
    for i in range(min(len(a),len(b)),-1,-1):
        if a.endswith(b[:i]):return a+b[i:]
old="123121321"
perms=list(dict.fromkeys(old[i:i+3] for i in range(len(old)-2) if len(set(old[i:i+3]))==3))
s=""
for p in perms:s=glue(s,p+"4"+p)
assert len(s)==33 and all(w in s for w in words)
print(s)
