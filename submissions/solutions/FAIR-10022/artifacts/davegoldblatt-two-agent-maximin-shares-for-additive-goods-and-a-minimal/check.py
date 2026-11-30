from itertools import product
M = 4
SPLITS = [([i for i in range(M) if k >> i & 1], [i for i in range(M) if not k >> i & 1]) for k in range(2 ** M)]
def add(v): return lambda S: sum(v[i] for i in S)
def mms2(f): return max(min(f(A), f(B)) for A, B in SPLITS)
# 1) additive goods: divide-and-choose on all 4^4 x 4^4 instances (item values 0..3)
vals = list(product(range(4), repeat=M))
mms = {v: mms2(add(v)) for v in vals}
for v1 in vals:
    f1 = add(v1)
    A, B = max(SPLITS, key=lambda p: min(f1(p[0]), f1(p[1])))  # divider uses its own MMS split
    assert min(f1(A), f1(B)) == mms[v1]
    for v2 in vals:
        f2 = add(v2)
        assert max(f2(A), f2(B)) >= mms[v2]  # chooser takes the better half
print('additive: certified on', len(vals) ** 2, 'instances')
# 2) monotone 0/1 valuations with complements (hypothetical)
def pairs(*ps): return lambda S: int(any(set(p) <= set(S) for p in ps))
f1, f2 = pairs((0, 2), (1, 3)), pairs((0, 1), (2, 3))
assert mms2(f1) == mms2(f2) == 1
best = max(min(f1([i for i in range(M) if lab[i] == 1]), f2([i for i in range(M) if lab[i] == 2]))
           for lab in product((0, 1, 2), repeat=M))  # label 0 = unallocated
assert best == 0
assert max(f2([0, 2]), f2([1, 3])) == 0  # chooser after agent 1 divides
print('complements: best guaranteed fraction of MMS =', best)
