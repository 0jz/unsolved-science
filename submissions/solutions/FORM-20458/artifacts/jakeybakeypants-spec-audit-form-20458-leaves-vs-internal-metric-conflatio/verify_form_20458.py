import itertools


def complete_digraph(n):
    return {v: [u for u in range(n) if u != v] for v in range(n)}  # in-neighbours


def out_branchings(n, inn, root=0):
    others = [v for v in range(n) if v != root]
    for choice in itertools.product(*[inn[v] for v in others]):
        par = dict(zip(others, choice))
        ok = True
        for v in others:
            x, steps = v, 0
            while x != root and steps <= n:
                x = par[x]
                steps += 1
            if x != root:
                ok = False
                break
        if ok:
            yield par


def leaves_internal(n, par, root=0):
    has_child = set(par.values())
    internal = len(has_child)  # root always has a child for n>=2
    return n - internal, internal


def exact_optima(n):
    inn = complete_digraph(n)
    maxL = minL = None
    minI = maxI = None
    cnt = 0
    for par in out_branchings(n, inn):
        L, I = leaves_internal(n, par)
        assert L + I == n
        cnt += 1
        maxL = L if maxL is None else max(maxL, L)
        minL = L if minL is None else min(minL, L)
        minI = I if minI is None else min(minI, I)
        maxI = I if maxI is None else max(maxI, I)
    return cnt, maxL, minL, minI, maxI


print('== 1. Exact optima coincide (leaves + internal = n), so the title\'s "or" is vacuous for exact values ==')
table = {}
for n in (4, 5, 6):
    cnt, maxL, minL, minI, maxI = exact_optima(n)
    table[n] = (maxL, minI)
    print(f'n={n}: #branchings={cnt} maxLeaves={maxL} minInternal={minI} (sum={maxL+minI}) '
          f'minLeaves={minL} maxInternal={maxI}')
    assert maxL + minI == n and minL + maxI == n

print()
print('== 2. Approximation / parameterized guarantees differ wildly between the two metrics ==')
print('Family: complete digraph on n=2m+1 vertices. OPT_leaves=n-1 (star), OPT_internal=1.')
print('Candidate: caterpillar (root->p1->...->pm, each p_i has one leaf child) has m leaves, m+1 internal.')
for m in (4, 8, 16, 64, 256, 1024):
    n = 2 * m + 1
    leaves, internal = m, m + 1
    r_leaf = (n - 1) / leaves
    r_int = internal / 1
    print(f'm={m:5d} n={n:5d} leaf-ratio OPT/ALG={r_leaf:.3f}  internal-ratio ALG/OPT={r_int:.1f}')
    assert leaves + internal == n
    assert r_leaf <= 2.0 + 1e-9 and r_int == m + 1
print('=> the SAME out-branching is a 2-approx for Max-Leaf but an (n-1)/2-approx for Min-Internal.')
print('   A claim of "approximation/FPT result for out-branchings" is not well-defined without saying which metric.')

print()
print('== 3. A finite exact-numeric check is passed by a hard-coded lookup (no algorithm) ==')
benchmark = {4: table[4][0], 5: table[5][0], 6: table[6][0]}


def cheat_solver(n):
    return benchmark.get(n, 0)  # lookup table, no algorithm at all


passed = all(cheat_solver(n) == v for n, v in benchmark.items())
print('cheater passes exact verification on fixed instances:', passed)
_, maxL7, _, _, _ = exact_optima(7)
print(f'unseen n=7: true max leaves={maxL7}, cheater returns {cheat_solver(7)} -> wrong, but the verifier never asks')
assert passed and cheat_solver(7) != maxL7

print()
print('CONCLUSION: FORM-20458 has no concrete formal statement (catalog text is a template), the tier1_formal /')
print('exact_numeric_verifier pairing cannot check an algorithmic / parameterized-complexity open problem,')
print('and the leaves-vs-internal metric conflation plus finite-instance checks admit trivially gameable submissions.')
