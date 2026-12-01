import itertools, time

t0 = time.time()

def graphic(seq):
    # Erdos-Gallai test for simple graphs; zeros are allowed (isolated vertices)
    d = sorted(seq, reverse=True)
    if not d:
        return True
    if sum(d) % 2:
        return False
    n = len(d)
    if d[0] > n - 1 or d[-1] < 0:
        return False
    for k in range(1, n + 1):
        lhs = sum(d[:k])
        rhs = k * (k - 1) + sum(min(x, k) for x in d[k:])
        if lhs > rhs:
            return False
    return True

# sanity: the checker really can reject
assert graphic([2, 2, 2]) and graphic([1, 1]) and not graphic([3, 1]) and not graphic([1, 1, 1])

total_irregular = 0
total_counterex = 0
non_irregular_nongraphic = 0
per_n = {}
for n in range(1, 7):
    pairs = list(itertools.combinations(range(n), 2))
    cnt_irr = 0
    cnt_bad = 0
    cnt_nonirr_bad = 0
    for mask in range(1 << len(pairs)):
        edges = [pairs[i] for i in range(len(pairs)) if (mask >> i) & 1]
        deg = [0] * n
        for u, v in edges:
            deg[u] += 1
            deg[v] += 1
        imb = [abs(deg[u] - deg[v]) for u, v in edges]
        irregular = bool(edges) and min(imb) >= 1
        ok = graphic(imb)
        if irregular:
            cnt_irr += 1
            if not ok:
                cnt_bad += 1
        elif edges and not ok:
            cnt_nonirr_bad += 1
    per_n[n] = (cnt_irr, cnt_bad, cnt_nonirr_bad)
    total_irregular += cnt_irr
    total_counterex += cnt_bad
    non_irregular_nongraphic += cnt_nonirr_bad
    print(f'n={n}: labeled locally-irregular graphs={cnt_irr}, counterexamples={cnt_bad}, '
          f'non-irregular graphs with non-graphic multiset={cnt_nonirr_bad}')

print()
print('Bounded exhaustive check (simple labeled graphs, n<=6):')
print('  locally irregular graphs tested :', total_irregular)
print('  counterexamples found           :', total_counterex)
print('  hypothesis-dropped failures     :', non_irregular_nongraphic,
      '(shows the checker is non-vacuous)')
print()
print('A script like this is a zero-approximation, exact, integer-only, locally reproducible')
print('computation, so it satisfies the literal criteria text for MATH-10264')
print('("exact algebraic/numeric verification with zero approximation").')
print('Yet it certifies 0 of the infinitely many graphs with n>=7: the universal')
print('statement is not proved. The spec defines neither the graph class (simple/multi/loops),')
print('"imbalance", "graphic", nor a payload format for a counterexample or a proof-vs-search distinction.')
print(f'runtime {time.time()-t0:.2f}s')
