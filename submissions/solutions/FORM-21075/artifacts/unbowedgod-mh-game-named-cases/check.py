#!/usr/bin/env python3
"""Independent brute force for the MH-game (no Lean): which player has a winning strategy?

Prints, for every group of order at most 11 (12 and more with --more), the players that can force a
win against the other two under each reading of the tie rule.  Plain backward induction with a memo.
"""
import itertools
import sys
from functools import lru_cache


def direct(*ms):
    els = list(itertools.product(*[range(m) for m in ms]))
    ix = {e: i for i, e in enumerate(els)}
    return [[ix[tuple((a + b) % m for a, b, m in zip(x, y, ms))] for y in els] for x in els]


def dihedral(n):  # r^i = i, s r^i = n + i
    def mul(x, y):
        if x < n:
            return (x + y) % n if y < n else n + (y - n - x) % n
        return n + (x - n + y) % n if y < n else (y - x) % n
    return [[mul(x, y) for y in range(2 * n)] for x in range(2 * n)]


def dicyclic(n):
    m = 2 * n

    def mul(x, y):
        if x < m:
            return (x + y) % m if y < m else m + (y - m - x) % m
        return m + (x - m + y) % m if y < m else (n + y - x) % m
    return [[mul(x, y) for y in range(2 * m)] for x in range(2 * m)]


def a4():
    ps = sorted(p for p in itertools.permutations(range(4))
                if sum(p[j] > p[i] for i in range(4) for j in range(i)) % 2 == 0)
    return [[ps.index(tuple(x[y[i]] for i in range(4))) for y in ps] for x in ps]


def wins(rule, s, owner, p):
    q, r = (p + 1) % 3, (p + 2) % 3
    lead = s[q] < s[p] > s[r]
    if rule == "top":
        return lead or (sorted(s)[2] == sorted(s)[1] and owner == p)
    if rule == "leaders":
        return lead or (s[p] >= s[q] and s[p] >= s[r] and owner == p)
    return owner == p if len(set(s)) < 3 else lead


def solve(t, rule, p):
    n = len(t)

    @lru_cache(maxsize=None)
    def rec(own, prods, cur):  # own[g] in {-1,0,1,2}; prods = sorted round products
        k = n - own.count(-1)
        if k == n:
            s = [0, 0, 0]
            for m in prods:
                s[own[m]] += 1
            return wins(rule, s, own[0], p)
        pl = k % 3
        for g in range(n):
            if own[g] < 0:
                c = g if pl == 0 else t[cur][g]
                done = pl == 2 or k + 1 == n
                o = own[:g] + (pl,) + own[g + 1:]
                w = rec(o, tuple(sorted(prods + (c,))) if done else prods, -1 if done else c)
                if w == (pl == p):
                    return w
        return pl != p
    return rec((-1,) * n, (), -1)


GROUPS = [("Z%d" % m, direct(m)) for m in range(1, 8)] + [
    ("Z2xZ2", direct(2, 2)), ("S3", dihedral(3)), ("Z8", direct(8)), ("Z4xZ2", direct(4, 2)),
    ("Z2xZ2xZ2", direct(2, 2, 2)), ("D4", dihedral(4)), ("Q8", dicyclic(2)), ("Z9", direct(9)),
    ("Z3xZ3", direct(3, 3)), ("Z10", direct(10)), ("D5", dihedral(5)), ("Z11", direct(11))]
MORE = [("Z12", direct(12)), ("Z2xZ6", direct(2, 6)), ("D6", dihedral(6)), ("Dic3", dicyclic(3)),
        ("A4", a4()), ("Z13", direct(13))]
MH = {"Z1", "Z2", "Z3", "Z4", "Z2xZ2", "Z5", "Z6", "S3", "Z7", "Z2xZ2xZ2", "Z10", "D5"}

if __name__ == "__main__":
    for name, t in GROUPS + (MORE if "--more" in sys.argv else []):
        res = {rule: "".join("ABC"[p] for p in range(3) if solve(t, rule, p)) or "-"
               for rule in ("top", "leaders", "anyTwo")}
        print(f"{name:9s}", res)
        assert set(res.values()) == ({"A"} if name in MH else {"-"}), name
    print("all as claimed")
