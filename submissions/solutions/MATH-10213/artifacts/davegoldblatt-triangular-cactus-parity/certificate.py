"""Select the feasible labeling target for triangular cacti and certify all triangle attachments through three blocks

A cactus formed by gluing t triangles at vertices has 3t edges and even degrees. The sum of its undirected edge differences is even: modulo two each |f(u)−f(v)| contributes f(u)+f(v), so every label is counted an even number of times. Hence graceful labels 1,…,3t are impossible for t≡2,3 modulo 4. In these cases the near-graceful target replaces 3t by 3t+1 and repairs the parity. This is a necessary filter, not general existence. The checker certifies the appropriate labeling for every construction through three blocks. A leaf of the block-cut tree reverses the attachment operation, so every such cactus has at least one history checked here. The paper by Dyer and coauthors proves much larger special families.

Run with Python 3.10 or later.
"""

from itertools import combinations, product
def check(attachments):
    edges=[]; v=1
    for a in attachments:
        edges.extend(((a,v),(a,v+1),(v,v+1)));v+=2
    m=len(edges); near=(m*(m+1)//2)%2
    target=set(range(1,m+1))
    if near: target.remove(m);target.add(m+1)
    order=sorted(range(v),key=lambda a:-sum(a in e for e in edges))
    adj=[{b for e in edges if a in e for b in e if b!=a} for a in range(v)]
    def go(labels,used):
        if len(labels)==v: return labels
        a=order[len(labels)]
        for val in range(m+near+1):
            if val in labels.values(): continue
            ds=[abs(val-labels[b]) for b in adj[a] if b in labels]
            if len(set(ds))!=len(ds) or not set(ds)<=target-used: continue
            result=go({**labels,a:val},used|set(ds))
            if result is not None:return result
    lab=go({},set())
    assert lab is not None and {abs(lab[a]-lab[b]) for a,b in edges}==target
    assert len(set(lab.values()))==v and min(lab.values())>=0 and max(lab.values())<=m+near
for t in range(1,4):
    for a in product(*(range(2*i+1) for i in range(t))):check(a)
print("All 19 triangle-attachment histories across 1, 2, and 3 blocks verified.")
