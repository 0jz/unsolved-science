import itertools, time

t0 = time.time()

def connected_without(n, edges, skip):
    adj = {i: [] for i in range(n)}
    for k, (a, b) in enumerate(edges):
        if k != skip:
            adj[a].append(b)
            adj[b].append(a)
    a, b = edges[skip]
    seen = {a}
    st = [a]
    while st:
        x = st.pop()
        for y in adj[x]:
            if y not in seen:
                seen.add(y)
                st.append(y)
    return b in seen

def bridgeless(n, edges):
    return all(connected_without(n, edges, k) for k in range(len(edges)))

def has_nz4flow(n, edges):
    # nowhere-zero Z2xZ2 flow: edge values in {1,2,3}, XOR at each vertex = 0
    m = len(edges)
    last = {}
    for k, (a, b) in enumerate(edges):
        last[a] = k
        last[b] = k
    s = [0] * n
    def rec(k):
        if k == m:
            return True
        a, b = edges[k]
        for v in (1, 2, 3):
            s[a] ^= v
            s[b] ^= v
            ok = True
            if last[a] == k and s[a] != 0:
                ok = False
            if ok and last[b] == k and s[b] != 0:
                ok = False
            if ok and rec(k + 1):
                s[a] ^= v
                s[b] ^= v
                return True
            s[a] ^= v
            s[b] ^= v
        return False
    return rec(0)

# Part 1: exhaustive 'exact' check of all labeled simple bridgeless graphs, n<=6.
# Every such graph has <10 vertices, so it is trivially Petersen-minor-free.
total = 0
bad = 0
for n in range(2, 7):
    pairs = list(itertools.combinations(range(n), 2))
    for mask in range(1, 1 << len(pairs)):
        edges = [pairs[i] for i in range(len(pairs)) if mask >> i & 1]
        if not bridgeless(n, edges):
            continue
        total += 1
        if not has_nz4flow(n, edges):
            bad += 1
print('Part 1: bridgeless graphs checked (n<=6):', total, 'counterexamples:', bad)
print('  -> an exact, zero-approximation finite check PASSES but proves nothing about the universal claim')

# Part 2: the Petersen graph (10 vertices) is the smallest relevant obstruction
P = []
for i in range(5):
    P.append((i, (i + 1) % 5))
    P.append((i, i + 5))
    P.append((5 + i, 5 + (i + 2) % 5))
print('Part 2: Petersen edges:', len(P), 'bridgeless:', bridgeless(10, P),
      'has nowhere-zero 4-flow:', has_nz4flow(10, P))
print('  -> hypothesis only bites at n>=10; any n<=9 check is vacuous for the Petersen-minor-free hypothesis')
assert bad == 0 and not has_nz4flow(10, P)
print('elapsed %.2fs' % (time.time() - t0))
