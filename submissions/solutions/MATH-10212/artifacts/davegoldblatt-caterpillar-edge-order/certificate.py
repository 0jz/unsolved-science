"""Construct graceful labels for every caterpillar from a consecutive edge ordering

Choose a spine path. At each spine vertex list its leaf edges in any order, then the forward spine edge if present. Consecutive edges share a vertex, and after the first edge the other endpoint is new because the existing partial tree is connected. The endpoints form two color classes. Label the first edge 0 and m, where m is the number of edges. Each new endpoint receives the next unused label inward from the side of the endpoint it replaces. The most recently used low and high labels are always the current edge's endpoints; exactly one advances one step at each transition. Edge differences are therefore m,m−1,…,1, and all labels are distinct. The singleton gets label zero. This recovers Rosa's caterpillar family within the graceful tree problem. The independently checked outputs include each vector of 0–3 pendant counts on spines through length six.

Run with Python 3.10 or later.
"""

from itertools import product
def verify(leaves):
    s=len(leaves); edges=[]; vertex=s
    for i,count in enumerate(leaves):
        for _ in range(count):
            edges.append((i,vertex));vertex+=1
        if i+1<s: edges.append((i,i+1))
    if not edges:
        assert vertex==1
        return
    m=len(edges); a,b=edges[0]; labels={a:0,b:m}; lo,hi=0,m
    for (a,b),(u,v) in zip(edges,edges[1:]):
        shared,=set((a,b))&set((u,v))
        old=b if shared==a else a
        new=v if shared==u else u
        assert new not in labels
        if labels[old]==lo:
            lo+=1;labels[new]=lo
        else:
            assert labels[old]==hi
            hi-=1;labels[new]=hi
    assert set(labels.values())==set(range(m+1))
    assert {abs(labels[a]-labels[b]) for a,b in edges}==set(range(1,m+1))
for length in range(1,7):
    for leaves in product(range(4),repeat=length): verify(leaves)
print("5460 spine descriptions checked.")
