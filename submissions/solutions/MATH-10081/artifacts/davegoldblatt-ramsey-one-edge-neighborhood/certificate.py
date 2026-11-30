"""Certify a published 42-vertex Ramsey coloring and classify every one-edge change

The data are the first graph6 line in McKay's collection of 328 Ramsey(5,5,42) graphs, with the complementary 328 omitted. We recompute clique and independent-set obstructions and classify the entire labelled single-edge neighborhood of that witness. For an edge recolored to color c, a newly monochromatic five-set must contain both endpoints, and its other three vertices form a c-triangle in their common c-neighborhood. This gives the exact number of violations for each of 861 possible flips. Summing the one-flip counts is independently checked by scanning all five-sets once and counting those with exactly one edge of the minority color. The witness gives the established R(5,5)≥43; its one-flip profile concerns this graph only.

Run with Python 3.10 or later.
"""

from collections import Counter
from itertools import combinations
raw="i?Udjp^j}?W@`bIRhHgk\\SY~ECeQS\\CniuKP]RQLdsX~F?b|L?h_SvygSNziSVdZ`P|CxamFHKax[PhPyVEYxAqkY\\_xCfYxNscNtb]k_uFsLruaJwr`nPMMc]\\qGhwyhfLjTELQ}T]h@qtuW"
n=ord(raw[0])-63;assert n==42
data=[(ord(ch)-63)>>k&1 for ch in raw[1:] for k in range(5,-1,-1)]
adj=[set() for _ in range(n)];i=0
for b in range(n):
    for a in range(b):
        if data[i]:adj[a].add(b);adj[b].add(a)
        i+=1
v=set(range(n));other=[v-{a}-s for a,s in enumerate(adj)]
profile=Counter()
for a,b in combinations(range(n),2):
    gain=other if b in adj[a] else adj
    common=gain[a]&gain[b]
    count=sum(c in gain[d] and e in gain[d] and e in gain[c] for c,d,e in combinations(common,3))
    profile[count]+=1
minor=0
for group in combinations(range(n),5):
    m=sum(b in adj[a] for a,b in combinations(group,2))
    assert 0<m<10
    minor+=m in (1,9)
assert sum(profile.values())==861 and sum(k*v for k,v in profile.items())==minor
print("New monochromatic K5 counts per flip and frequencies:",sorted(profile.items()))
