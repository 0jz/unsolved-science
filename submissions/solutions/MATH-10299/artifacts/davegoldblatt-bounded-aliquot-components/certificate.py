"""Classify bounded aliquot trajectories while distinguishing first exits from arithmetic divergence

Fix a height H and draw an edge n→σ(n)−n for 2≤n≤H; 1 terminates. Replace a successor above H with an exit. Every starting point then either reaches 1, reaches a cycle entirely in the box, or crosses the height boundary before either occurs. A walk with a locally repeated state certifies a cycle; the deterministic map lets its predecessors inherit the classification. The sieve below computes exact proper-divisor sums through 20,000, then independently recomputes the sums on all cycle vertices by trial divisors. The period-five component containing 12496 is a positive control against classifying only perfect and amicable cycles. An exit makes no assertion about the unbounded arithmetic orbit.

Run with Python 3.10 or later.
"""

from collections import Counter
from math import isqrt
H=20000
s=[0]*(H+1)
for d in range(1,H//2+1):
    for n in range(2*d,H+1,d):s[n]+=d
classes={1:"terminates"};cycles=set()
for start in range(2,H+1):
    path=[];seen={};n=start
    while n<=H and n not in classes and n not in seen:
        seen[n]=len(path);path.append(n);n=s[n]
    if n>H:out="exits"
    elif n in classes:out=classes[n]
    else:
        cyc=tuple(path[seen[n]:]);j=cyc.index(min(cyc));cyc=cyc[j:]+cyc[:j]
        cycles.add(cyc);out="cycle-"+str(len(cyc))
    for n in path:classes[n]=out
def proper(n):
    ds={v for d in range(1,isqrt(n)+1) if n%d==0 for v in (d,n//d)}
    return sum(ds)-n
for c in cycles:assert all(proper(a)==b for a,b in zip(c,c[1:]+c[:1]))
assert (12496,14288,15472,14536,14264) in cycles and len(classes)==H
print("Seeds by outcome:",Counter(classes.values()),"cycles by period:",Counter(map(len,cycles)))
