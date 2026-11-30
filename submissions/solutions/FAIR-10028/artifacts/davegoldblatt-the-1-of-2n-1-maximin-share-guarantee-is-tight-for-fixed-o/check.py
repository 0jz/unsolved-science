from functools import lru_cache
from itertools import product

def mms_brute(vals, N):
    best = 0
    for lab in product(range(N), repeat=len(vals)):
        s = [0] * N
        for v, l in zip(vals, lab):
            s[l] += v
        best = max(best, min(s))
    return best

def mms_two_types(b, B, s, N):
    # b goods worth B and s goods worth 1: largest t such that N bundles all reach t
    @lru_cache(None)
    def ok(b, s, k, t):
        if k == 0:
            return True
        return any(ok(b - i, s - max(0, t - i * B), k - 1, t)
                   for i in range(b + 1) if max(0, t - i * B) <= s)
    t = 0
    while ok(b, s, N, t + 1):
        t += 1
    return t

def round_robin(vals, n):  # identical valuations: each pick takes the best remaining good
    order = sorted(range(len(vals)), key=lambda j: (-vals[j], j))
    got = [0] * n
    for k, j in enumerate(order):
        got[k % n] += vals[j]
    return got

for n in range(2, 7):
    big, small = n - 1, n * (n - 1)
    last = round_robin([n] * big + [1] * small, n)[-1]
    lo = mms_two_types(big, n, small, 2 * n - 1)
    hi = mms_two_types(big, n, small, 2 * n - 2)
    assert last == lo == n - 1 and hi == n
    print('n =', n, 'round-robin last:', last, '1-of-(2n-1) MMS:', lo, '1-of-(2n-2) MMS:', hi)

v3 = [3, 3, 1, 1, 1, 1, 1, 1]
m4, m5 = mms_brute(v3, 4), mms_brute(v3, 5)
assert round_robin(v3, 3) == [5, 5, 2] and (m4, m5) == (3, 2)
assert mms_two_types(2, 3, 6, 4) == m4 and mms_two_types(2, 3, 6, 5) == m5
bundles = [[3, 1], [3, 1], [1, 1, 1, 1]]
assert sorted(sum(bundles, [])) == sorted(v3) and min(map(sum, bundles)) >= m4
print('n = 3: 1-of-4 MMS', m4, 'met by bundles worth', [sum(b) for b in bundles])
