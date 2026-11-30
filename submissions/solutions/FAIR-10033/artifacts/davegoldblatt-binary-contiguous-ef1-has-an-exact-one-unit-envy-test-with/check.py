from itertools import product

def v(u, S):
    return sum(u[g] for g in S)

def ef1(u, Ai, Aj, ends_only):
    rests = [Aj[1:], Aj[:-1]] if ends_only else [Aj[:k] + Aj[k + 1:] for k in range(len(Aj))]
    return any(v(u, Ai) >= v(u, S) for S in rests)

first, strict_fail = {}, 0
for m in range(2, 7):
    for u1, u2 in product(product((0, 1), repeat=m), repeat=2):
        two_umax = 2 * max(u1 + u2)
        cuts = [(list(range(c)), list(range(c, m))) for c in range(1, m)]
        for L, R in cuts:
            for u, Ai, Aj in ((u1, L, R), (u1, R, L), (u2, L, R), (u2, R, L)):
                e = v(u, Aj) - v(u, Ai)
                any1, end1 = ef1(u, Ai, Aj, False), ef1(u, Ai, Aj, True)
                strict_fail += e < two_umax and not any1
                if e <= two_umax and not any1:
                    first.setdefault('weak', (m, u, Ai, Aj))
                if e < two_umax and any1 and not end1:
                    first.setdefault('ends', (m, u, Ai, Aj))
        assert any(ef1(u1, X, Y, True) and ef1(u2, Y, X, True)
                   for L, R in cuts for X, Y in ((L, R), (R, L)))
assert strict_fail == 0
assert first['weak'][0] == 3 and first['ends'][0] == 4
print('strict-bound failures of any-good EF1:', strict_fail)
print('smallest envy <= 2umax but not EF1 (m, values, held, envied):', first['weak'])
print('smallest envy < 2umax, EF1 only via a middle good:', first['ends'])
