#!/usr/bin/env python3
"""Exact verifier: minimum Euler Sombor index for given order n and number p of pendant vertices.

Standard library only.  No floating point enters any decision.

EUS(G) = sum over edges uv of f(d_u, d_v),  f(x, y) = sqrt(x^2 + y^2 + x*y).

THEOREM.  Let G be a connected graph with n vertices, exactly p of them of degree 1.
  p = 0, n >= 3:  EUS >= 2*sqrt(3)*n, equality iff G = C_n.
  p = 1, n >= 5:  EUS >= 2*sqrt(3)*(n-4) + 3*sqrt(19) + sqrt(7), equality iff G is a cycle with one
                  pendant path of length >= 2.   (n = 4: the paw is the only such graph.)
  p = 2, n >= 3:  EUS >= 2*sqrt(3)*(n-3) + 2*sqrt(7), equality iff G = P_n.
  3 <= p <= n-2:  put q = n-p (number of non-pendant vertices), d = 2 + floor((p-3)/q), h = d+1,
                  a = p - 2 - (d-2)*q  (so 1 <= a <= q),  b = q - a,  c = (d-1)*a + 2.
                  If d <= 14, then EUS >= M(n,p), where
                    sub-regime A (b <= c):  M = (a-1) f(h,h) + b f(d,h) + (c-b) f(1,h) + (d-1) b f(1,d)
                    sub-regime B (b >= c):  M = (a-1) f(h,h) + c f(d,h) + (b-c) f(d,d) + p f(1,d)
                  with equality iff G is a tree whose non-pendant vertices have degree d or h, whose
                  degree-h vertices induce a subtree, and in which
                    (A) no two degree-d vertices are adjacent   /   (B) no leaf is adjacent to a degree-h vertex.
                  d <= 14 is equivalent to p <= (13n + 2)/14.  For d = 2 (n >= 2p-2):
                    B (n >= 3p-2):  M = 2 r3 n + (r7 + r19 - 3 r3) p - 5 r3
                    A (n <= 3p-2):  M = (r19 + r7 - r13) n + (3 r13 + 3 r3 - 2 r19 - 2 r7) p - (9 r3 + 2 r13 - 2 r19 - 2 r7)
For d >= 15 the formula M is FALSE in general.  The tree with one vertex of degree 17 joined to 13
vertices of degree 16 and 4 vertices of degree 15, all other places being leaves, has n = 269, p = 251
(level 15) and a smaller index than M(269, 251); see check (9).  The minimum for d >= 15 is open.

PROOF SCHEME (what this file checks).  Write m_ij for the number of edges with end degrees i <= j and
n_i for the number of vertices of degree i.  Then n = sum m_ij (1/i + 1/j), m = sum m_ij, p = sum_j m_1j.
Fix d >= 2, let H be the set of vertices of degree >= d+1 and suppose H is non-empty.  Every component
C of G - H is joined to H by t_C >= 1 edges, and counting degrees in C gives
    (S_d)   n_1 - sum_{i=3..d} (i-2) n_i  <=  (number of edges between G - H and H),
with equality iff every component of G - H is a tree joined to H by exactly one edge.  In edge-type
form (S_d) reads sum m_ij s_ij >= 0 with
    s_ij = [i <= d < j] - [i = 1] + g(i) + g(j),   g(e) = (e-2)/e for 3 <= e <= d, else 0.
For constants (A, tau, mu, sigma) put
    r_ij = f(i,j) - A*(1/i + 1/j) - tau - mu*[i = 1] - sigma*s_ij           (reduced cost),
so that identically  EUS = A n + tau m + mu p + sigma * sum m_ij s_ij + sum m_ij r_ij.
If tau > 0, sigma >= 0 and all r_ij >= 0, then m >= n-1 and (S_d) give
    EUS >= (A + tau) n + mu p - tau      for every connected graph with maximum degree >= d+1,
with equality iff G is a tree, (S_d) is tight (if sigma > 0) and every edge type present has r_ij = 0.
For each d and each sub-regime the four constants are the unique solution of r = 0 on four edge types:
    A: (1,d) (1,h) (d,h) (h,h)        B: (1,d) (d,d) (d,h) (h,h).
A graph with (n,p) in level d has sum of non-pendant degrees >= d q + a > d q, hence maximum degree
>= d+1, so both bounds apply to it; the trees described in the theorem satisfy all equality conditions.
The cases p <= 2 use certificate "0" (A = -3 r3, tau = 5 r3, mu = r7 - r3/2, sigma = 0), which needs no
structural inequality; p = 1 additionally uses m >= n and a two-line case split (see the note).

Checked here, exactly:
  (1) each certificate is solved in exact arithmetic; tau > 0, sigma >= 0, A < 0, mu > 0;
  (2) r_ij >= 0 for all degrees up to explicit cut-offs J1 (i = 1) and J2 (i >= 2), with r_ij = 0 exactly
      on the four defining types; beyond the cut-offs r_ij > 0 follows from f(1,j) > j + 1/2,
      f(i,j) >= (sqrt(3)/2)(i + j) and s_ij < 3, and the cut-off inequalities are verified exactly;
  (3) (S_d) on every enumerated connected graph with maximum degree >= d+1, for every d <= 14;
  (4) both bounds of every applicable level on every enumerated connected graph;
  (5) for a grid of (n,p): the explicit extremal tree is built, has n vertices and p leaves, satisfies the
      equality conditions, and its EUS equals M(n,p) and the certificate bound;
  (6) for every enumerated class (n,p): the exact minimum equals the theorem's value and the minimisers
      are exactly the graphs described (edge-type description and structural description agree);
  (7) enumeration counts against independent formulas (Otter for trees, Burnside for unicyclic graphs,
      OEIS A000088 / A001349 for graphs);
  (8) all trees with 2 or 3 non-pendant vertices up to a larger order: for these the formula M is
      correct at every level tested (a data point, not part of the theorem);
  (9) the explicit counterexample to M at level 15, compared exactly.
Enumerated: all graphs with n <= N (default 8, max 9), unicyclic graphs with n <= U, all trees with
n <= T.  The proof covers all n; the enumeration is an independent check.

Usage: python eus_pendant_min_verifier.py [--max-n 8] [--max-uni 12] [--max-tree 16] [--out FILE]
"""
import argparse, json, sys, time
from fractions import Fraction as Fr
from itertools import combinations
from math import isqrt, gcd

A000088 = {1: 1, 2: 2, 3: 4, 4: 11, 5: 34, 6: 156, 7: 1044, 8: 12346, 9: 274668}
A001349 = {1: 1, 2: 1, 3: 2, 4: 6, 5: 21, 6: 112, 7: 853, 8: 11117, 9: 261080}

# ---------------------------------------------------------------- exact numbers: Q-combinations of sqrt(squarefree)
_SF = {}
def sqfree(a):
    r = _SF.get(a)
    if r is None:
        k, s, x, p = 1, 1, a, 2
        while p * p <= x:
            e = 0
            while x % p == 0:
                x //= p; e += 1
            k *= p ** (e // 2)
            if e & 1: s *= p
            p += 1
        r = _SF[a] = (k, s * x)
    return r

class V(dict):
    """sum of c_s*sqrt(s), s squarefree, c_s rational (Fraction or int)."""
    @staticmethod
    def sqrt(a, c=1):
        k, s = sqfree(a)
        return V({s: Fr(c) * k})
    @staticmethod
    def num(c):
        return V({1: Fr(c)}) if c else V()
    def __add__(self, o):
        r = V(self)
        for s, c in o.items():
            r[s] = r.get(s, 0) + c
            if r[s] == 0: del r[s]
        return r
    def __neg__(self): return V({s: -c for s, c in self.items()})
    def __sub__(self, o): return self + (-o)
    def scale(self, c):
        c = Fr(c)
        return V({s: v * c for s, v in self.items()}) if c else V()
    def sign(self):
        if not self: return 0
        den = 1
        for c in self.values():
            den = den * Fr(c).denominator // gcd(den, Fr(c).denominator)
        d = {s: int(Fr(c) * den) for s, c in self.items()}
        P = 32
        while True:
            lo = hi = 0
            for s, c in d.items():
                r = isqrt(s << (2 * P)); exact = (r * r == s << (2 * P))
                if c > 0: lo += c * r; hi += c * (r if exact else r + 1)
                else:     lo += c * (r if exact else r + 1); hi += c * r
            if lo > 0: return 1
            if hi < 0: return -1
            P *= 2
            if P > 1 << 16: raise ArithmeticError("sign not separated")
    def key(self): return tuple(sorted((s, Fr(c)) for s, c in self.items()))
    def __str__(self):
        if not self: return "0"
        out = []
        for s, c in sorted(self.items()):
            c = Fr(c)
            cs = str(c) if c.denominator == 1 else f"({c})"
            out.append(cs if s == 1 else (("" if c == 1 else "-" if c == -1 else cs + "*") + f"sqrt({s})"))
        return " + ".join(out).replace("+ -", "- ")
    def dec(self, digits=9):
        den = 1
        for c in self.values(): den = den * Fr(c).denominator // gcd(den, Fr(c).denominator)
        q = 10 ** (digits + 3)
        tot = sum(int(Fr(c) * den) * isqrt(s * q * q) for s, c in self.items())
        sgn = "-" if tot < 0 else ""; tot = abs(tot)
        whole, frac = divmod(tot, q * den)
        return f"{sgn}{whole}.{str(frac * q // (q * den)).zfill(digits + 3)[:digits]}"

def f(i, j): return V.sqrt(i * i + j * j + i * j)
r3, r7, r13, r19 = V.sqrt(3), V.sqrt(7), V.sqrt(13), V.sqrt(19)

D_MAX = 14

def g_coef(e, d): return Fr(e - 2, e) if 3 <= e <= d else Fr(0)

def s_coef(i, j, d):
    return (1 if i <= d < j else 0) - (1 if i == 1 else 0) + g_coef(i, d) + g_coef(j, d)

def tight_types(d, sub):
    h = d + 1
    return [(1, d), (1, h), (d, h), (h, h)] if sub == "A" else [(1, d), (d, d), (d, h), (h, h)]

def solve_certificate(d, sub):
    """Exact solution (A, tau, mu, sigma) of r_ij = 0 on the four defining edge types."""
    T = tight_types(d, sub)
    M = [[Fr(1, i) + Fr(1, j), Fr(1), Fr(1 if i == 1 else 0), Fr(s_coef(i, j, d))] for i, j in T]
    rhs = [f(i, j) for i, j in T]
    n = 4; inv = [[Fr(int(r == k)) for k in range(n)] for r in range(n)]
    M = [row[:] for row in M]
    for col in range(n):                                   # Gauss-Jordan over Q
        piv = next(r for r in range(col, n) if M[r][col] != 0)
        M[col], M[piv] = M[piv], M[col]; inv[col], inv[piv] = inv[piv], inv[col]
        pv = M[col][col]
        M[col] = [x / pv for x in M[col]]; inv[col] = [x / pv for x in inv[col]]
        for r in range(n):
            if r != col and M[r][col] != 0:
                fac = M[r][col]
                M[r] = [x - fac * y for x, y in zip(M[r], M[col])]
                inv[r] = [x - fac * y for x, y in zip(inv[r], inv[col])]
    sol = []
    for k in range(n):
        v = V()
        for l in range(n): v = v + rhs[l].scale(inv[k][l])
        sol.append(v)
    return dict(d=d, sub=sub, A=sol[0], tau=sol[1], mu=sol[2], sigma=sol[3], tight=set(T))

CERT0 = dict(d=2, sub="0", A=r3.scale(-3), tau=r3.scale(5), mu=r7 - r3.scale(Fr(1, 2)), sigma=V(),
             tight={(1, 2), (2, 2), (3, 3)})
CERTS = {(d, sub): solve_certificate(d, sub) for d in range(2, D_MAX + 1) for sub in "AB"}

def reduced_cost(C, i, j):
    r = f(i, j) - C["A"].scale(Fr(1, i) + Fr(1, j)) - C["tau"]
    if i == 1: r = r - C["mu"]
    if C["sigma"]:
        s = s_coef(i, j, C["d"])
        if s: r = r - C["sigma"].scale(s)
    return r

def bound(C, n, p):
    return (C["A"] + C["tau"]).scale(n) + C["mu"].scale(p) - C["tau"]

def ceil_V(v):
    """Smallest integer >= v (v > 0), decided exactly."""
    k = int(v.dec(3).split(".")[0])
    while (V.num(k) - v).sign() < 0: k += 1
    while k > 0 and (V.num(k - 1) - v).sign() >= 0: k -= 1
    return k

def check_one_certificate(C):
    A, tau, mu, sigma = C["A"], C["tau"], C["mu"], C["sigma"]
    basic = {"A < 0": A.sign() < 0, "tau > 0": tau.sign() > 0, "mu > 0": mu.sign() > 0,
             "sigma >= 0": sigma.sign() >= 0}
    if C["sub"] != "0": basic["sigma > 0"] = sigma.sign() > 0
    # cut-offs.  A < 0 and s_ij < 3, s_ij >= -1, so the amount subtracted from f(i,j) is
    #   < tau + mu + 3 sigma (i = 1)   and   < tau + 3 sigma (i >= 2).
    # i = 1: f(1,j) > j + 1/2, so r > 0 once j + 1/2 >= tau + mu + 3 sigma, i.e. for j >= J1.
    # i >= 2: f(i,j) >= (sqrt(3)/2)(i + j) >= (sqrt(3)/2)(2 + j), so r > 0 once
    #         (sqrt(3)/2)(2 + j) >= tau + 3 sigma, i.e. for j >= J2.
    U1 = tau + mu + sigma.scale(3); U2 = tau + sigma.scale(3)
    J1 = ceil_V(U1 - V.num(Fr(1, 2)))
    J2 = 0
    while (r3.scale(Fr(2 + J2, 2)) - U2).sign() < 0: J2 += 1
    basic["J1 + 1/2 >= tau + mu + 3 sigma"] = (V.num(J1) + V.num(Fr(1, 2)) - U1).sign() >= 0
    basic["(sqrt(3)/2)(2 + J2) >= tau + 3 sigma"] = (r3.scale(Fr(2 + J2, 2)) - U2).sign() >= 0
    neg = []; tight = set(); smallest = None
    pairs = [(1, j) for j in range(2, J1 + 1)] + [(i, j) for i in range(2, J2 + 1) for j in range(i, J2 + 1)]
    for i, j in pairs:
        r = reduced_cost(C, i, j); s = r.sign()
        if s < 0: neg.append([i, j])
        elif s == 0: tight.add((i, j))
        else:
            if smallest is None or (r - smallest[0]).sign() < 0: smallest = (r, [i, j])
    ok = all(basic.values()) and not neg and tight == C["tight"]
    return {"d": C["d"], "sub": C["sub"], "A": str(A), "tau": str(tau), "mu": str(mu), "sigma": str(sigma),
            "approx": {"A": A.dec(6), "tau": tau.dec(6), "mu": mu.dec(6), "sigma": sigma.dec(6)},
            "cutoffs": {"J1": J1, "J2": J2}, "pairs_checked": len(pairs), "conditions": basic,
            "negative_reduced_costs": neg, "tight_types": sorted(tight),
            "tight_types_as_claimed": tight == C["tight"],
            "smallest_positive_reduced_cost": [smallest[0].dec(6), smallest[1]] if smallest else None,
            "ok": ok}, ok

def check_certificates():
    out = {}; ok = True
    r0, k0 = check_one_certificate(CERT0); out["0"] = r0; ok &= k0
    for (d, sub), C in sorted(CERTS.items()):
        r, k = check_one_certificate(C); out[f"d={d},{sub}"] = r; ok &= k
    # beyond D_MAX the same recipe fails; record the first failing level as a fact about the method
    C = solve_certificate(D_MAX + 1, "A"); h = D_MAX + 2
    out["first_level_where_the_recipe_fails"] = {
        "d": D_MAX + 1, "sub": "A", "negative_reduced_cost_at": [h + 1, h + 1],
        "value": reduced_cost(C, h + 1, h + 1).dec(6), "is_negative": reduced_cost(C, h + 1, h + 1).sign() < 0}
    return out, ok

# ---------------------------------------------------------------- the claimed minimum and extremal trees
def level(n, p):
    q = n - p; d = 2 + (p - 3) // q; a = p - 2 - (d - 2) * q; b = q - a
    return q, d, a, b, (d - 1) * a + 2

def claimed_min(n, p):
    """M(n,p) for 3 <= p <= n-2 (the minimum when d <= D_MAX; not the minimum in general beyond)."""
    q, d, a, b, cap = level(n, p); h = d + 1
    if b <= cap:
        return (f(h, h).scale(a - 1) + f(d, h).scale(b) + f(1, h).scale(cap - b) + f(1, d).scale((d - 1) * b)), d, "A"
    return (f(h, h).scale(a - 1) + f(d, h).scale(cap) + f(d, d).scale(b - cap) + f(1, d).scale(p)), d, "B"

def extremal_tree(n, p):
    """Adjacency lists of one tree of the extremal family for (n,p), 3 <= p <= n-2."""
    q, d, a, b, cap = level(n, p); h = d + 1
    adj = [[] for _ in range(a)]; want = [h] * a
    def join(u, v): adj[u].append(v); adj[v].append(u)
    for v in range(1, a): join(v - 1, v)                    # degree-h vertices on a path
    slots = [v for v in range(a) for _ in range(h - len(adj[v]))]
    dq = []                                                 # degree-d vertices with free slots
    for k in range(b):
        adj.append([]); want.append(d); v = len(adj) - 1
        if slots: join(slots.pop(), v)
        else:
            u = dq[0]; join(u, v)
            if len(adj[u]) == d: dq.pop(0)
        if len(adj[v]) < d: dq.append(v)
    for v in range(len(want)):                              # fill with leaves
        while len(adj[v]) < want[v]:
            adj.append([]); join(v, len(adj) - 1)
    return adj

# ---------------------------------------------------------------- graphs (general)
def nbrs(mask):
    out = []
    while mask:
        b = mask & -mask; out.append(b.bit_length() - 1); mask ^= b
    return out

def refine(N, col):
    n = len(col); k = len(set(col))
    while True:
        sig = [(col[v], tuple(sorted([col[u] for u in N[v]]))) for v in range(n)]
        rank = {s: i for i, s in enumerate(sorted(set(sig)))}
        col = [rank[s] for s in sig]
        if len(rank) == k: return col
        k = len(rank)

def canon(adj):
    n = len(adj); N = [nbrs(a) for a in adj]; best = [None]
    def leaf(col):
        new = [0] * n
        for v in range(n):
            m = 0
            for u in N[v]: m |= 1 << col[u]
            new[col[v]] = m
        t = tuple(new)
        if best[0] is None or t < best[0]: best[0] = t
    def search(col):
        cells = {}
        for v, c in enumerate(col): cells.setdefault(c, []).append(v)
        if len(cells) == n: leaf(col); return
        tgt = min((c for c in cells if len(cells[c]) > 1), key=lambda c: (len(cells[c]), c))
        tried = []
        for v in cells[tgt]:
            bv = 1 << v
            if any((adj[u] & ~bv) == (adj[v] & ~(1 << u)) for u in tried): continue
            tried.append(v)
            c2 = [2 * c + 1 for c in col]; c2[v] -= 1
            search(refine(N, c2))
    search(refine(N, [len(x) for x in N]))
    return best[0]

def all_graphs(max_n, log):
    levels = {1: {(0,)}}
    for n in range(2, max_n + 1):
        t0 = time.time(); new = set(); bit = 1 << (n - 1)
        for adj in levels[n - 1]:
            deg = [bin(a).count("1") for a in adj]; dmin = min(deg)
            forced = [u for u in range(n - 1) if deg[u] == dmin]
            for k in range(0, dmin + 2):
                if k <= dmin: subsets = combinations(range(n - 1), k)
                else:
                    if len(forced) > k: continue
                    rest = [u for u in range(n - 1) if deg[u] != dmin]
                    subsets = (tuple(forced) + c for c in combinations(rest, k - len(forced)))
                for S in subsets:
                    a2 = list(adj); m = 0
                    for u in S: a2[u] |= bit; m |= 1 << u
                    a2.append(m); new.add(canon(a2))
        levels[n] = new
        log(f"  graphs on {n} vertices: {len(new)}  ({time.time() - t0:.1f}s)")
    return levels

def is_connected(adj):
    n = len(adj); seen = 1; frontier = 1
    while frontier:
        nxt = 0; fr = frontier
        while fr:
            b = fr & -fr; nxt |= adj[b.bit_length() - 1]; fr ^= b
        frontier = nxt & ~seen; seen |= nxt
    return seen == (1 << n) - 1

def unicyclic_graphs(max_n, log):
    levels = {}
    for n in range(3, max_n + 1):
        t0 = time.time(); new = set(); cyc = [0] * n
        for i in range(n):
            j = (i + 1) % n; cyc[i] |= 1 << j; cyc[j] |= 1 << i
        new.add(canon(cyc)); bit = 1 << (n - 1)
        for adj in levels.get(n - 1, ()):
            for u in range(n - 1):
                a2 = list(adj); a2[u] |= bit; a2.append(1 << u); new.add(canon(a2))
        levels[n] = new
        log(f"  unicyclic graphs on {n} vertices: {len(new)}  ({time.time() - t0:.1f}s)")
    return levels

def unicyclic_count(N):
    """Burnside count of unicyclic graphs by order (independent of the generator)."""
    r = rooted_tree_counts(N); R = r + [0] * (N + 1 - len(r))
    def mul(a, b):
        c = [0] * (N + 1)
        for i, x in enumerate(a):
            if x:
                for j in range(N + 1 - i):
                    if b[j]: c[i + j] += x * b[j]
        return c
    def power(a, e):
        out = [1] + [0] * N
        for _ in range(e): out = mul(out, a)
        return out
    def subst(a, k):
        c = [0] * (N + 1)
        for i, x in enumerate(a):
            if i * k <= N: c[i * k] = x
        return c
    tot_all = [0] * (N + 1); R2 = subst(R, 2)
    for g in range(3, N + 1):
        tot = [0] * (N + 1)
        for j in range(g):
            d = gcd(g, j) if j else g
            tot = [x + y for x, y in zip(tot, power(subst(R, g // d), d))]
        if g % 2:
            tot = [x + g * y for x, y in zip(tot, mul(R, power(R2, (g - 1) // 2)))]
        else:
            t1 = mul(mul(R, R), power(R2, (g - 2) // 2)); t2 = power(R2, g // 2)
            tot = [x + (g // 2) * (y + z) for x, y, z in zip(tot, t1, t2)]
        for n in range(g, N + 1): tot_all[n] += tot[n] // (2 * g)
    return tot_all

# ---------------------------------------------------------------- trees
def rooted_tree_counts(N):
    r = [0, 1]
    for n in range(1, N):
        s = 0
        for k in range(1, n + 1):
            s += sum(d * r[d] for d in range(1, k + 1) if k % d == 0) * r[n - k + 1]
        r.append(s // n)
    return r

def free_tree_counts(N):
    """Otter's formula: t(n) = r(n) - (1/2) * (sum_{i+j=n} r(i) r(j) - [n even] r(n/2))."""
    r = rooted_tree_counts(N); t = [0] * (N + 1)
    for n in range(1, N + 1):
        s = sum(r[i] * r[n - i] for i in range(1, n))
        if n % 2 == 0: s -= r[n // 2]
        t[n] = r[n] - s // 2
    return t

def tree_code(adj):
    """Canonical string of an unrooted tree (AHU encoding rooted at the centre / central edge)."""
    n = len(adj)
    if n == 1: return "()"
    deg = [len(a) for a in adj]; layer = [v for v in range(n) if deg[v] == 1]; left = n
    while left > 2:                                   # peel leaves layer by layer
        left -= len(layer); nxt = []
        for v in layer:
            for u in adj[v]:
                deg[u] -= 1
                if deg[u] == 1: nxt.append(u)
            deg[v] = 0
        layer = nxt
    centres = layer
    def enc(v, par):
        return "(" + "".join(sorted(enc(u, v) for u in adj[v] if u != par)) + ")"
    if len(centres) == 1: return enc(centres[0], -1)
    a, b = enc(centres[0], centres[1]), enc(centres[1], centres[0])
    return min(a, b) + "|" + max(a, b)

def tree_from_code(code):
    adj = []
    def parse(s):
        stack = []; root = None
        for ch in s:
            if ch == "(":
                adj.append([]); v = len(adj) - 1
                if stack: adj[stack[-1]].append(v); adj[v].append(stack[-1])
                else: root = v
                stack.append(v)
            else: stack.pop()
        return root
    parts = code.split("|"); roots = [parse(x) for x in parts]
    if len(roots) == 2: adj[roots[0]].append(roots[1]); adj[roots[1]].append(roots[0])
    return adj

def trees(max_n, log):
    levels = {1: {"()"}}
    for n in range(2, max_n + 1):
        t0 = time.time(); new = set()
        for code in levels[n - 1]:
            adj = tree_from_code(code)
            adj.append([])
            for u in range(n - 1):
                adj[u].append(n - 1); adj[n - 1] = [u]
                new.add(tree_code(adj))
                adj[u].pop()
        levels[n] = new
        if n >= 12: log(f"  trees on {n} vertices: {len(new)}  ({time.time() - t0:.1f}s)")
    return levels

# ---------------------------------------------------------------- per-graph profile
def profile_from_edges(deg, edge_list):
    """-> (n, m, p, types) with types = sorted tuple of ((i,j), count)."""
    cnt = {}
    for u, v in edge_list:
        i, j = deg[u], deg[v]
        if i > j: i, j = j, i
        cnt[(i, j)] = cnt.get((i, j), 0) + 1
    return (len(deg), len(edge_list), deg.count(1), tuple(sorted(cnt.items())))

def profile_bitmask(adj):
    deg = [bin(a).count("1") for a in adj]
    E = [(i, j) for i in range(len(adj)) for j in range(i + 1, len(adj)) if adj[i] >> j & 1]
    return profile_from_edges(deg, E), deg, E

def profile_adjlist(adj):
    deg = [len(a) for a in adj]
    E = [(u, v) for u in range(len(adj)) for v in adj[u] if u < v]
    return profile_from_edges(deg, E), deg, E

_EUS = {}
def eus_of(types):
    v = _EUS.get(types)
    if v is None:
        v = V()
        for (i, j), c in types: v = v + f(i, j).scale(c)
        _EUS[types] = v
    return v

def low_high_slack(prof, d):
    """sum m_ij s_ij for (S_d):  (#edges between G-H and H) - n_1 + sum_{i=3..d} (i-2) n_i."""
    n, m, p, types = prof
    tot = Fr(0)
    for (i, j), cnt in types: tot += cnt * s_coef(i, j, d)
    return tot

def low_high_slack_direct(deg, E, d):
    """(S_d) evaluated from the definition: edges between degree <= d and degree >= d+1 vertices,
    minus n_1, plus sum_{i=3..d} (i-2) n_i."""
    cross = sum(1 for u, v in E if (deg[u] <= d) != (deg[v] <= d))
    return cross - deg.count(1) + sum(x - 2 for x in deg if 3 <= x <= d)

_RC = {}
def identity_defect(C, prof):
    """EUS - [A n + tau m + mu p + sigma*slack + sum m_ij r_ij]; must be exactly 0."""
    n, m, p, types = prof
    tot = C["A"].scale(n) + C["tau"].scale(m) + C["mu"].scale(p)
    if C["sigma"]: tot = tot + C["sigma"].scale(low_high_slack(prof, C["d"]))
    for (i, j), cnt in types:
        key = (C["d"], C["sub"], i, j)
        r = _RC.get(key)
        if r is None: r = _RC[key] = reduced_cost(C, i, j)
        tot = tot + r.scale(cnt)
    return (eus_of(types) - tot).sign()

def in_family(d, sub, prof):
    """Equality conditions of certificate (d, sub), in edge-type form."""
    n, m, p, types = prof
    allowed = CERTS[(d, sub)]["tight"]
    return m == n - 1 and all(k in allowed for k, _ in types) and low_high_slack(prof, d) == 0

def structural_family(d, sub, deg, E):
    """The description used in the theorem, evaluated without edge-type counts."""
    n = len(deg); h = d + 1
    if len(E) != n - 1 or any(x not in (1, d, h) for x in deg): return False
    adj = [[] for _ in range(n)]
    for u, v in E: adj[u].append(v); adj[v].append(u)
    high = [v for v in range(n) if deg[v] == h]
    if not high: return False
    seen = {high[0]}; stack = [high[0]]
    while stack:
        v = stack.pop()
        for u in adj[v]:
            if deg[u] == h and u not in seen: seen.add(u); stack.append(u)
    if len(seen) != len(high): return False                 # degree-h vertices induce a subtree
    if sub == "A":
        return not any(deg[u] == d and deg[v] == d for u, v in E) if d != 1 else False
    return not any((deg[u] == 1 and deg[v] == h) or (deg[v] == 1 and deg[u] == h) for u, v in E)

def small_p_value(n, p):
    if p == 0 and n >= 3: return r3.scale(2 * n)
    if p == 1 and n >= 5: return r3.scale(2 * (n - 4)) + r19.scale(3) + r7
    if p == 1 and n == 4: return r3.scale(2) + r19.scale(2) + r13
    if p == 2 and n >= 3: return r3.scale(2 * (n - 3)) + r7.scale(2)
    return None

# ---------------------------------------------------------------- main run
def run(max_n, max_uni, max_tree, grid_n, small_q_n, log):
    R = {"parameters": {"max_n_all_graphs": max_n, "max_n_unicyclic": max_uni, "max_n_trees": max_tree,
                        "construction_grid_max_n": grid_n, "small_q_max_n": small_q_n, "D_MAX": D_MAX}}
    log("Solving and checking certificates ...")
    certs, ok_cert = check_certificates()
    R["certificates"] = certs
    d2_ok = ((CERTS[(2, "B")]["A"] + CERTS[(2, "B")]["tau"] - r3.scale(2)).sign() == 0
             and (CERTS[(2, "B")]["mu"] - (r7 + r19 - r3.scale(3))).sign() == 0
             and (CERTS[(2, "B")]["tau"] - r3.scale(5)).sign() == 0
             and (CERTS[(2, "A")]["A"] + CERTS[(2, "A")]["tau"] - (r19 + r7 - r13)).sign() == 0
             and (CERTS[(2, "A")]["mu"] - (r13.scale(3) + r3.scale(3) - r19.scale(2) - r7.scale(2))).sign() == 0
             and (CERTS[(2, "A")]["tau"] - (r3.scale(9) + r13.scale(2) - r19.scale(2) - r7.scale(2))).sign() == 0)
    R["d=2 closed forms as stated"] = d2_ok

    # ---- exact inequalities used in the cases p = 1 and p = 2
    mu0 = CERT0["mu"]
    R["small_p_inequalities"] = {
        "p=1, unicyclic: pendant path of length 1 is worse: sqrt(13)+2sqrt(3)-sqrt(19)-sqrt(7) > 0":
            (r13 + r3.scale(2) - r19 - r7).sign() > 0,
        "p=1, m >= n+1: tau_0 + mu_0 > 3sqrt(19)+sqrt(7)-8sqrt(3)":
            (CERT0["tau"] + mu0 - (r19.scale(3) + r7 - r3.scale(8))).sign() > 0,
        "p=2: (A_0+tau_0) n + 2 mu_0 - tau_0 equals 2sqrt(3)(n-3)+2sqrt(7) for n = 3..200":
            all((bound(CERT0, n, 2) - (r3.scale(2 * (n - 3)) + r7.scale(2))).sign() == 0 for n in range(3, 201)),
        "p=0: f(i,j) >= f(2,2) for 2 <= i <= j <= 60 with equality only at (2,2)":
            all(((f(i, j) - f(2, 2)).sign() > 0) != ((i, j) == (2, 2)) for i in range(2, 61) for j in range(i, 61)),
    }
    small_ok = all(R["small_p_inequalities"].values())

    # ---- (5) explicit extremal trees on a grid
    log("Building extremal trees on a grid ...")
    grid = {"cases": 0, "failures": []}
    for n in range(5, grid_n + 1):
        for p in range(3, n - 1):
            q, d, a, b, cap = level(n, p)
            if d > D_MAX: continue
            grid["cases"] += 1
            adj = extremal_tree(n, p)
            prof, deg, E = profile_adjlist(adj)
            M, dd, sub = claimed_min(n, p)
            e = eus_of(prof[3])
            good = (prof[0] == n and prof[2] == p and prof[1] == n - 1 and dd == d
                    and in_family(d, sub, prof) and structural_family(d, sub, deg, E)
                    and (e - M).sign() == 0 and (e - bound(CERTS[(d, sub)], n, p)).sign() == 0)
            other = "B" if sub == "A" else "A"                # the other sub-regime's bound is not larger
            good &= (bound(CERTS[(d, other)], n, p) - e).sign() <= 0
            if b == cap: good &= in_family(d, other, prof)
            if not good and len(grid["failures"]) < 5: grid["failures"].append([n, p, d, sub])
    R["construction_grid"] = grid

    classes = {}
    stats = {"S_tests": 0, "S_violations": 0, "S_edge_form_vs_direct_mismatch": 0,
             "B0_tests": 0, "B0_violations": 0, "bound_tests": 0, "bound_violations": 0,
             "identity_tests": 0, "identity_defects": 0, "family_tests": 0, "family_mismatch": 0}
    seen_prof = {}
    def feed(prof, deg, E, source):
        n, m, p, types = prof
        dmax = max(deg)
        if prof not in seen_prof:                              # everything here depends on the profile only
            e = eus_of(types)
            s_t = s_v = b_t = b_v = 0
            for d in range(2, min(dmax - 1, D_MAX) + 1):       # levels with H non-empty
                s_t += 1; s_v += low_high_slack(prof, d) < 0
                for sub in "AB":
                    b_t += 1; b_v += (e - bound(CERTS[(d, sub)], n, p)).sign() < 0
            i_t = 1; i_v = identity_defect(CERT0, prof) != 0   # bookkeeping identity
            if 3 <= p <= n - 2 and level(n, p)[1] <= D_MAX:
                dl = level(n, p)[1]
                for sub in "AB":
                    i_t += 1; i_v += identity_defect(CERTS[(dl, sub)], prof) != 0
            seen_prof[prof] = (s_t, s_v, b_t, b_v, (e - bound(CERT0, n, p)).sign() < 0, i_t, i_v)
        s_t, s_v, b_t, b_v, b0, i_t, i_v = seen_prof[prof]
        stats["identity_tests"] += i_t; stats["identity_defects"] += i_v
        for d in range(2, min(dmax - 1, D_MAX) + 1):           # per graph: definition vs edge-type form
            stats["S_edge_form_vs_direct_mismatch"] += low_high_slack_direct(deg, E, d) != low_high_slack(prof, d)
        stats["S_tests"] += s_t; stats["S_violations"] += s_v
        stats["bound_tests"] += b_t; stats["bound_violations"] += b_v
        stats["B0_tests"] += 1; stats["B0_violations"] += b0
        if 3 <= p <= n - 2:
            q, d, a, b, cap = level(n, p)
            if d <= D_MAX:
                for sub in "AB":
                    stats["family_tests"] += 1
                    stats["family_mismatch"] += in_family(d, sub, prof) != structural_family(d, sub, deg, E)
        slot = classes.setdefault((n, p), {}).setdefault(prof, [0, E, set()])
        slot[0] += 1; slot[2].add(source)

    enum = {}; ok_enum = True
    log("Enumerating all graphs ...")
    levels = all_graphs(max_n, log)
    for n in levels:
        conn = [g for g in levels[n] if is_connected(g)]
        e = {"graphs": len(levels[n]), "A000088": A000088[n], "connected": len(conn), "A001349": A001349[n]}
        e["match"] = e["graphs"] == e["A000088"] and e["connected"] == e["A001349"]; ok_enum &= e["match"]
        enum[f"graphs n={n}"] = e
        if n >= 3:
            for g in conn:
                prof, deg, E = profile_bitmask(g); feed(prof, deg, E, "all")
    log("Enumerating unicyclic graphs ...")
    uni = unicyclic_graphs(max_uni, log); ucount = unicyclic_count(max_uni)
    for n in uni:
        e = {"unicyclic": len(uni[n]), "burnside_count": ucount[n], "match": len(uni[n]) == ucount[n]}
        ok_enum &= e["match"]; enum[f"unicyclic n={n}"] = e
        if n > max_n:
            for g in uni[n]:
                prof, deg, E = profile_bitmask(g); feed(prof, deg, E, "unicyclic")
    log("Enumerating trees ...")
    tl = trees(max_tree, log); tcount = free_tree_counts(max_tree)
    for n in tl:
        e = {"trees": len(tl[n]), "otter_count": tcount[n], "match": len(tl[n]) == tcount[n]}
        ok_enum &= e["match"]; enum[f"trees n={n}"] = e
        if n > max_n:
            for code in tl[n]:
                prof, deg, E = profile_adjlist(tree_from_code(code)); feed(prof, deg, E, "trees")
    R["enumeration"] = enum

    # ---- (6) theorem vs enumeration
    log("Comparing the theorem with the enumerated minima ...")
    compared = []; fails = []; table = {}
    for (n, p) in sorted(classes):
        profs = classes[(n, p)]
        best = None; arg = []
        for prof in profs:
            e = eus_of(prof[3])
            if best is None: best, arg = e, [prof]; continue
            s = (e - best).sign()
            if s < 0: best, arg = e, [prof]
            elif s == 0: arg.append(prof)
        scope = "all connected graphs" if n <= max_n else ("trees and unicyclic graphs" if n <= max_uni else "trees only")
        row = {"n": n, "p": p, "scope": scope, "min_EUS": str(best), "approx": best.dec(),
               "n_minimisers": sum(profs[q_][0] for q_ in arg),
               "minimisers_are_trees": all(q_[1] == q_[0] - 1 for q_ in arg),
               "minimiser_degree_sequences": sorted({tuple(sorted(_deg(profs[q_][1], n), reverse=True)) for q_ in arg})[:4],
               "minimiser_edge_types": sorted({" ".join(f"{i}-{j}:{cnt}" for (i, j), cnt in q_[3]) for q_ in arg})[:4]}
        if p <= 2:
            claim = small_p_value(n, p)
            if claim is None or (scope == "trees only" and p <= 1): table[f"n={n},p={p}"] = row; continue
            good = (best - claim).sign() == 0
            row.update(regime=f"p={p}", claimed=str(claim), agrees=good)
        elif p <= n - 2:
            M, d, sub = claimed_min(n, p)
            q, _, a, b, cap = level(n, p)
            good = (best - M).sign() == 0
            fam = [q_ for q_ in profs if in_family(d, sub, q_)] if d <= D_MAX else None
            if fam is not None: good &= sorted(fam) == sorted(arg)      # minimisers = the described family
            row.update(regime=f"d={d},{sub}", level={"q": q, "d": d, "a": a, "b": b, "cap": cap},
                       claimed=str(M), agrees=good, proved=d <= D_MAX)
        else:
            table[f"n={n},p={p}"] = row; continue                       # p = n-1: the star, only graph
        compared.append(row); table[f"n={n},p={p}"] = row
        if not good: fails.append(row)
    def tally(key): 
        out = {}
        for r in compared: out[r[key]] = out.get(r[key], 0) + 1
        return dict(sorted(out.items()))
    by_d = {}
    for r in compared:
        k = r["regime"].split(",")[0]; by_d[k] = by_d.get(k, 0) + 1
    R["theorem_check"] = {"classes_compared": len(compared), "failures": fails, "by_level": dict(sorted(by_d.items())),
                          "by_scope": tally("scope")}
    R["lemma_and_bounds"] = stats
    R["classes"] = table

    # ---- (8) trees with 2 or 3 non-pendant vertices, far beyond D_MAX
    log("Trees with 2 or 3 non-pendant vertices ...")
    sq = {"cases": 0, "max_level": 0, "failures": []}
    for n in range(5, small_q_n + 1):
        for q in (2, 3):
            p = n - q
            if p < 3: continue
            best = None
            if q == 2:
                for x in range(1, p // 2 + 1):
                    y = p - x; e = f(x + 1, y + 1) + f(1, x + 1).scale(x) + f(1, y + 1).scale(y)
                    if best is None or (e - best).sign() < 0: best = e
            else:
                for x in range(1, p - 1):
                    for z in range(x, p - x + 1):
                        y = p - x - z
                        if y < 0: continue
                        dx, dy, dz = x + 1, y + 2, z + 1
                        e = (f(*sorted((dx, dy))) + f(*sorted((dy, dz))) + f(1, dx).scale(x)
                             + f(1, dy).scale(y) + f(1, dz).scale(z))
                        if best is None or (e - best).sign() < 0: best = e
            M, d, sub = claimed_min(n, p)
            sq["cases"] += 1; sq["max_level"] = max(sq["max_level"], d)
            if (best - M).sign() != 0 and len(sq["failures"]) < 5: sq["failures"].append([n, p, d])
    R["small_q_check"] = sq

    # ---- (9) the formula M is not the minimum at level 15
    adj = [[]]; want = [17]
    for dv in [16] * 13 + [15] * 4:
        adj.append([]); want.append(dv); adj[0].append(len(adj) - 1); adj[-1].append(0)
    for v in range(len(want)):
        while len(adj[v]) < want[v]:
            adj.append([v]); adj[v].append(len(adj) - 1)
    prof, deg, E = profile_adjlist(adj)
    e = eus_of(prof[3]); M, dlev, sub = claimed_min(prof[0], prof[2])
    R["counterexample_level_15"] = {
        "tree": "one vertex of degree 17 joined to 13 vertices of degree 16 and 4 of degree 15; all other places are leaves",
        "n": prof[0], "p": prof[2], "is_tree": prof[1] == prof[0] - 1, "level": dlev, "sub_regime": sub,
        "EUS": str(e), "EUS_approx": e.dec(), "M": str(M), "M_approx": M.dec(),
        "M_minus_EUS_approx": (M - e).dec(), "EUS_strictly_below_M": (M - e).sign() > 0}
    cx_ok = (prof[0] == 269 and prof[2] == 251 and prof[1] == 268 and dlev == 15 and (M - e).sign() > 0)

    summary = {
        "certificates valid for d = 2..14 (exact solve, reduced costs >= 0, tight sets, cut-offs)": ok_cert,
        "d = 2 certificates equal the closed forms stated": d2_ok,
        "recipe fails at d = 15 (so the theorem stops at 14)": certs["first_level_where_the_recipe_fails"]["is_negative"],
        "the formula M itself fails at level 15 (explicit tree, n = 269, p = 251, exact)": cx_ok,
        "extremal trees exist and attain the bound on the whole grid": not grid["failures"] and grid["cases"] > 0,
        "(S_d) holds on every enumerated graph with max degree >= d+1": stats["S_violations"] == 0
            and stats["S_edge_form_vs_direct_mismatch"] == 0,
        "bookkeeping identity EUS = A n + tau m + mu p + sigma*slack + sum m r holds exactly": stats["identity_defects"] == 0,
        "exact inequalities for p = 0, 1, 2": small_ok,
        "EUS >= B_0 on every enumerated connected graph": stats["B0_violations"] == 0,
        "EUS >= both bounds of every applicable level on every enumerated connected graph": stats["bound_violations"] == 0,
        "edge-type and structural descriptions of the extremal families agree": stats["family_mismatch"] == 0,
        "claimed minimum and minimisers agree with every enumerated class": not fails and len(compared) > 0,
        "formula agrees with all trees having 2 or 3 non-pendant vertices": not sq["failures"],
        "enumeration counts match independent formulas": ok_enum,
    }
    R["summary"] = summary; R["all_checks_pass"] = all(summary.values())
    return R

def _deg(E, n):
    d = [0] * n
    for u, v in E: d[u] += 1; d[v] += 1
    return d

def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--max-n", type=int, default=8); ap.add_argument("--max-uni", type=int, default=12)
    ap.add_argument("--max-tree", type=int, default=16); ap.add_argument("--grid-n", type=int, default=60)
    ap.add_argument("--small-q-n", type=int, default=70)
    ap.add_argument("--out", default=""); ap.add_argument("--quiet", action="store_true")
    a = ap.parse_args()
    if not (3 <= a.max_n <= 9 and a.max_n <= a.max_uni <= 16 and a.max_uni <= a.max_tree <= 22):
        ap.error("need 3 <= --max-n <= 9, --max-n <= --max-uni <= 16, --max-uni <= --max-tree <= 22")
    log = (lambda s: None) if a.quiet else (lambda s: print(s, file=sys.stderr, flush=True))
    t0 = time.time(); R = run(a.max_n, a.max_uni, a.max_tree, a.grid_n, a.small_q_n, log)
    R["runtime_seconds"] = round(time.time() - t0, 1); R["python"] = sys.version.split()[0]
    if a.out:
        with open(a.out, "w", encoding="utf-8") as fh: json.dump(R, fh, indent=1)
    print(json.dumps({"summary": R["summary"], "all_checks_pass": R["all_checks_pass"],
                      "classes_compared": R["theorem_check"]["classes_compared"],
                      "runtime_seconds": R["runtime_seconds"]}, indent=1))
    return 0 if R["all_checks_pass"] else 1

if __name__ == "__main__":
    sys.exit(main())
