"""Independent exhaustive check of Theorem 2.7 of Yuan-Zhang-Zhou for k=2 (ring C_24, 24 requests):
pi(D)=4, w(D)=5, and no routing attains both minima."""
k = 2; n = 12 * k
D = []
def both(a, b): D.extend([(a % n, b % n), (b % n, a % n)])
for i in range(1, k + 1):
    both(i - 1, 6 * k - i)                 # D1
    both(4 * k + i - 1, 9 * k + i - 1)     # D2
    both(8 * k + i - 1, k + i - 1)         # D3
    both(2 * k + i - 1, 4 * k - i)         # D4
    both(6 * k + i - 1, 8 * k - i)         # D5
    both(10 * k + i - 1, 12 * k - i)       # D6
assert len(D) == 12 * k and len({s for s, _ in D}) == 12 * k and {t for _, t in D} == {s for s, _ in D}
# clockwise arcs are bits 0..n-1, anticlockwise arcs bits n..2n-1 (arc over edge e_i)
def paths(s, t):
    cw = 0; j = s
    while j != t: cw |= 1 << j; j = (j + 1) % n
    acw = 0; j = s
    while j != t: j = (j - 1) % n; acw |= 1 << (n + j)
    return cw, acw
P = [paths(s, t) for s, t in D]
order = sorted(range(len(D)), key=lambda i: -min(bin(p).count("1") for p in P[i]))
def colourable(sel, K):
    sel = sorted(sel, key=lambda p: -bin(p).count("1"))
    used = [0] * K
    def rec(i):
        if i == len(sel): return True
        seen = set()
        for c in range(K):
            if used[c] & sel[i] == 0 and used[c] not in seen:
                seen.add(used[c]); used[c] |= sel[i]
                if rec(i + 1): return True
                used[c] ^= sel[i]
        return False
    return rec(0)
def routings(maxload):
    load = [0] * (2 * n); sel = []
    arcs = [[[a for a in range(2 * n) if p >> a & 1] for p in pr] for pr in P]
    def rec(d):
        if d == len(order): yield list(sel); return
        i = order[d]
        for b in (0, 1):
            A = arcs[i][b]
            for a in A: load[a] += 1
            if all(load[a] <= maxload for a in A):
                sel.append(P[i][b]); yield from rec(d + 1); sel.pop()
            for a in A: load[a] -= 1
    yield from rec(0)
r3 = sum(1 for _ in routings(3)); print("routings with max load <= 3:", r3)
tot = ok4 = ok5 = 0
for R in routings(4):
    tot += 1; ok4 += colourable(R, 4); ok5 += colourable(R, 5)
print("routings with max load <= 4:", tot, " 4-colourable:", ok4, " 5-colourable:", ok5)
print("some load<=5 routing is 5-colourable:", any(colourable(R, 5) for R in routings(5)))
