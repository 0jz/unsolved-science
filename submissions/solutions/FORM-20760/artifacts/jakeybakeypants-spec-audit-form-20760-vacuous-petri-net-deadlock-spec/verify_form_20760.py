from collections import deque

PLACES = ['iA','a1','a2','iB','b1','b2','R1','R2']
BASE_T = {
    'tA1': ({'iA':1,'R1':1}, {'a1':1}),
    'tA2': ({'a1':1,'R2':1}, {'a2':1}),
    'tA3': ({'a2':1}, {'iA':1,'R1':1,'R2':1}),
    'tB1': ({'iB':1,'R2':1}, {'b1':1}),
    'tB2': ({'b1':1,'R1':1}, {'b2':1}),
    'tB3': ({'b2':1}, {'iB':1,'R1':1,'R2':1}),
}
M0 = {'iA':1,'iB':1,'R1':1,'R2':1}

def build(extra_place=None, extra_init=0, consume=(), produce=()):
    places = list(PLACES) + ([extra_place] if extra_place else [])
    trans = {}
    for t,(pre,post) in BASE_T.items():
        pre = dict(pre); post = dict(post)
        if t in consume: pre[extra_place] = pre.get(extra_place,0)+1
        if t in produce: post[extra_place] = post.get(extra_place,0)+1
        trans[t] = (pre,post)
    m0 = tuple(M0.get(p,0) for p in PLACES) + ((extra_init,) if extra_place else ())
    return places, trans, m0

def enabled(m, pre, idx):
    return all(m[idx[p]] >= w for p,w in pre.items())

def fire(m, pre, post, idx):
    l = list(m)
    for p,w in pre.items(): l[idx[p]] -= w
    for p,w in post.items(): l[idx[p]] += w
    return tuple(l)

def graph(places, trans, m0):
    idx = {p:i for i,p in enumerate(places)}
    seen = {m0}; edges = {}; q = deque([m0])
    while q:
        m = q.popleft(); edges[m] = []
        for t,(pre,post) in trans.items():
            if enabled(m, pre, idx):
                n = fire(m, pre, post, idx)
                edges[m].append((t,n))
                if n not in seen:
                    seen.add(n); q.append(n)
    return edges

def reach_from(edges, s):
    seen = {s}; q = [s]
    while q:
        m = q.pop()
        for _,n in edges[m]:
            if n not in seen:
                seen.add(n); q.append(n)
    return seen

def analyze(name, places, trans, m0):
    e = graph(places, trans, m0)
    dead_markings = [m for m in e if not e[m]]
    # L4-liveness per transition: from every reachable marking, t can still be enabled later
    reach = {m: reach_from(e, m) for m in e}
    fired_somewhere = {t for m in e for t,_ in e[m]}
    live_t = set()
    for t in trans:
        if all(any(t == tt for r in reach[m] for tt,_ in e[r]) for m in e):
            live_t.add(t)
    dead_t = sorted(set(trans) - fired_somewhere)
    print(f'{name:28s} states={len(e):3d} dead_markings={len(dead_markings)} '
          f'deadlock_free={len(dead_markings)==0} live_transitions={len(live_t)}/6 never_fireable={dead_t}')
    return e, dead_markings, live_t, dead_t

# 1. Uncontrolled plant
P, T, m0 = build()
e0, d0, l0, dt0 = analyze('uncontrolled', P, T, m0)

# 2. Mutex supervisor (permissive-loss, but live)
P, T, m0 = build('C', 1, consume=('tA1','tB1'), produce=('tA3','tB3'))
e1, d1, l1, dt1 = analyze('mutex supervisor', P, T, m0)

# 3. Degenerate supervisor: control place with 0 tokens permanently blocks process A
P, T, m0 = build('Z', 0, consume=('tA1',), produce=())
e2, d2, l2, dt2 = analyze('kill-process-A supervisor', P, T, m0)

# 4. Maximally permissive reference (original markings from which no deadlock is reachable)
reach0 = {m: reach_from(e0, m) for m in e0}
bad = {m for m in e0 if any(r in d0 for r in reach0[m])}
start = next(iter(e0))
Po, To, mo = build()
start = mo
safe = {start}; q = [start]
while q:
    m = q.pop()
    for _,n in e0[m]:
        if n not in bad and n not in safe:
            safe.add(n); q.append(n)
print(f'optimal (max-permissive) controlled states = {len(safe)} of {len(e0)} uncontrolled')

assert len(d0) > 0
assert len(d1) == 0 and len(l1) == 6
assert len(d2) == 0 and len(l2) < 6 and len(dt2) == 3
print()
print('PROOF: the kill-process-A supervisor has zero dead markings, so it satisfies')
print('"deadlock-free" under exact integer arithmetic (zero approximation), yet 3/6 transitions')
print(f'can never fire and it keeps only {len(e2)} states vs the optimal {len(safe)}.')
print('The spec fixes no net, no property (deadlock-free vs live), no permissiveness metric,')
print('and no verifier input schema, so a degenerate controller passes any literal reading.')
