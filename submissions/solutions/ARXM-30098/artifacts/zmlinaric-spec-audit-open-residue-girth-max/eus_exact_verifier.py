#!/usr/bin/env python3
"""Exact small-order verifier for the Euler Sombor index results behind ARXM-30098.

Standard library only.  No floating point enters any decision.

EUS(G) = sum over edges uv of sqrt(d_u^2 + d_v^2 + d_u d_v).

Exactness
---------
Every EUS value and every closed-form bound is stored as an integer vector over
the basis {sqrt(s) : s squarefree}.  Square roots of distinct squarefree
integers are linearly independent over Q, so two values are equal iff their
vectors are equal, and the sign of a non-zero vector is decided by integer
interval arithmetic (math.isqrt) at increasing precision.  Decimal strings in
the output are for display only.

Enumeration
-----------
* all graphs on n <= N vertices up to isomorphism (vertex extension by a
  minimum-degree vertex + canonical form), cross-checked against OEIS A000088
  (graphs) and A001349 (connected graphs);
* all unicyclic graphs on n <= U vertices (pendant-vertex extension + C_n),
  cross-checked, for every order AND every girth class, against an independent
  Burnside count (cycles of rooted trees under the dihedral group), against
  OEIS A001429, and for n <= N against the filtered list of connected graphs.

Claims checked (Das & Bera, arXiv:2507.17246v1; published version: MATCH Commun.
Math. Comput. Chem. 95(3), 901-918, doi:10.46793/match.95-3.16625; theorem numbers
are those of the arXiv v1 TeX source, which is the text that was checked)
-----------------------------------------------------------------------------
T_uni   Theorem 2.3: minimum EUS of unicyclic graphs of order n and girth g.
T_conn  Theorem 2.5: same minimum over connected graphs of order n, girth g.
L_edge  Lemma 2.4:   EUS(G) < EUS(G + uv) for every non-edge uv.
T_pend  Theorem 2.7: maximum EUS of connected graphs with p pendant vertices.
        The printed statement fails at p = n-2: K_{n,n-2} is the star S_n, which
        has n-1 pendant vertices, so the bound is strict and never attained.
T_pend_fix  corrected boundary case p = n-2 (n >= 4): the unique maximiser is
        the double star S(n-3,1) with
        EUS = (n-3)*sqrt(n^2-3n+3) + sqrt(7) + sqrt(n^2-2n+4).
        Checked by enumeration and, over the whole double-star family
        S(a,b), a+b = n-2, a >= b >= 1 (these are all connected graphs with
        n-2 pendants), for every n <= 300.

New partial result on the part the paper leaves open (maximum for given girth)
----------------------------------------------------------------------------
T_max34  g = 3: the unique maximiser over connected graphs of order n >= 3 and
         girth 3 is K_n (immediate from Lemma 2.4).
         g = 4: for every triangle-free graph G of order n (connected or not),
             EUS(G) <= floor(n^2/4) * sqrt(n^2 - floor(n^2/4)),
         with equality iff G = K_{floor(n/2),ceil(n/2)}; for n >= 4 this graph
         is connected with girth 4, so it is the unique maximiser of that class.
         Proof chain, each link checked exactly on every enumerated graph:
           (a) triangle-free  =>  d_u + d_v <= n on every edge uv;
           (b) M2 := sum_{uv} d_u d_v >= 4 m^3 / n^2          (all graphs);
           (c) EUS^2 <= m * sum_{uv}(d_u^2+d_v^2+d_u d_v) <= m (m n^2 - M2)
                     <= m^2 n^2 - 4 m^4 / n^2 =: h(m);
           (d) Mantel: m <= floor(n^2/4), unique extremal graph;
           (e) odd n = 2k+1, m0 = k(k+1):  n^2 (m0^2 (n^2 - m0) - h(m0 - 1))
               = 15k^6+45k^5+69k^4+63k^3+2k^2-22k+3 > 0 for k >= 1
               (identity and positivity checked by exact polynomial arithmetic).

Data for what remains open (no closed form claimed here)
--------------------------------------------------------
open_max_girth    max EUS over connected graphs of order n and girth g
open_min_pendant  min EUS over connected graphs of order n with p pendants
chem_uni_max      max EUS over unicyclic graphs with maximum degree <= 4

Usage:  python eus_exact_verifier.py [--max-n 8] [--max-uni 12] [--out results.json]
Exit code 0 iff every enumeration count matches OEIS and every check listed in
EXPECTED below has the recorded outcome.
"""
import argparse, json, sys, time
from itertools import combinations
from math import isqrt, comb, gcd

A000088 = {1: 1, 2: 2, 3: 4, 4: 11, 5: 34, 6: 156, 7: 1044, 8: 12346, 9: 274668}
A001349 = {1: 1, 2: 1, 3: 2, 4: 6, 5: 21, 6: 112, 7: 853, 8: 11117, 9: 261080}
A001429 = {3: 1, 4: 2, 5: 5, 6: 13, 7: 33, 8: 89, 9: 240, 10: 657, 11: 1806,
           12: 5026, 13: 13999, 14: 39260, 15: 110381, 16: 311465}

# ---------------------------------------------------------------- independent counts
def unicyclic_counts_by_girth(N):
    """{(n, g): number of unicyclic graphs of order n and girth g}, by Burnside's lemma.

    A unicyclic graph is a g-cycle with a rooted tree hung on each cycle vertex,
    up to the dihedral group D_g.  Rooted trees are counted by the classical
    recurrence (OEIS A000081); nothing here uses the graph generator.
    """
    r = [0, 1]
    for n in range(1, N):
        s = 0
        for k in range(1, n + 1):
            s += sum(d * r[d] for d in range(1, k + 1) if k % d == 0) * r[n - k + 1]
        r.append(s // n)
    R = r + [0] * (N + 1 - len(r))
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
    out = {}
    R2 = subst(R, 2)
    for g in range(3, N + 1):
        tot = [0] * (N + 1)
        for j in range(g):                              # rotations
            d = gcd(g, j) if j else g
            t = power(subst(R, g // d), d)
            tot = [x + y for x, y in zip(tot, t)]
        if g % 2:                                       # reflections
            t = mul(R, power(R2, (g - 1) // 2))
            tot = [x + g * y for x, y in zip(tot, t)]
        else:
            t1 = mul(mul(R, R), power(R2, (g - 2) // 2)); t2 = power(R2, g // 2)
            tot = [x + (g // 2) * (y + z) for x, y, z in zip(tot, t1, t2)]
        for n in range(g, N + 1):
            assert tot[n] % (2 * g) == 0
            out[(n, g)] = tot[n] // (2 * g)
    return out

# ---------------------------------------------------------------- exact numbers
_SF = {}
def sqfree(a):
    """a = k*k*s with s squarefree -> (k, s)."""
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
        s *= x
        r = _SF[a] = (k, s)
    return r

def vec_add(v, a, c=1):
    """v += c*sqrt(a)."""
    if c:
        k, s = sqfree(a)
        v[s] = v.get(s, 0) + c * k
        if v[s] == 0: del v[s]
    return v

def vec_key(v):
    return tuple(sorted(v.items()))

def vec_sign(key_a, key_b=()):
    """Exact sign of A - B for keys of sqrt-vectors."""
    d = dict(key_a)
    for s, c in key_b:
        d[s] = d.get(s, 0) - c
    d = {s: c for s, c in d.items() if c}
    if not d:
        return 0
    P = 32
    while True:
        lo = hi = 0
        for s, c in d.items():
            r = isqrt(s << (2 * P))            # r <= sqrt(s)*2^P < r+1
            exact = (r * r == s << (2 * P))
            if c > 0:
                lo += c * r; hi += c * (r if exact else r + 1)
            else:
                lo += c * (r if exact else r + 1); hi += c * r
        if lo > 0: return 1
        if hi < 0: return -1
        P *= 2
        if P > 1 << 16:
            raise ArithmeticError("sign not separated")

def vec_str(key):
    if not key: return "0"
    out = []
    for s, c in key:
        t = (str(c) if s == 1 else ("" if c == 1 else "-" if c == -1 else f"{c}*") + f"sqrt({s})")
        out.append(t)
    return " + ".join(out).replace("+ -", "- ")

def vec_dec(key, digits=9):
    """Display-only decimal (truncated), computed from integers."""
    P = 10 ** (2 * (digits + 3))
    tot = sum(c * isqrt(s * P) for s, c in key)
    q = 10 ** (digits + 3)
    sgn = "-" if tot < 0 else ""
    tot = abs(tot)
    return f"{sgn}{tot // q}.{str(tot % q).zfill(digits + 3)[:digits]}"

# ---------------------------------------------------------------- graphs
def nbrs(mask):
    out = []
    while mask:
        b = mask & -mask
        out.append(b.bit_length() - 1)
        mask ^= b
    return out

def refine(N, col):
    n = len(col)
    k = len(set(col))
    while True:
        sig = [(col[v], tuple(sorted([col[u] for u in N[v]]))) for v in range(n)]
        rank = {s: i for i, s in enumerate(sorted(set(sig)))}
        col = [rank[s] for s in sig]
        if len(rank) == k:
            return col
        k = len(rank)

def canon(adj):
    """Canonical form (tuple of adjacency bitmasks) by individualisation-refinement."""
    n = len(adj)
    N = [nbrs(a) for a in adj]
    best = [None]
    def leaf(col):
        new = [0] * n
        for v in range(n):
            m = 0
            for u in N[v]:
                m |= 1 << col[u]
            new[col[v]] = m
        t = tuple(new)
        if best[0] is None or t < best[0]:
            best[0] = t
    def search(col):
        cells = {}
        for v, c in enumerate(col):
            cells.setdefault(c, []).append(v)
        if len(cells) == n:
            leaf(col); return
        tgt = min((c for c in cells if len(cells[c]) > 1), key=lambda c: (len(cells[c]), c))
        tried = []
        for v in cells[tgt]:
            bv = 1 << v
            skip = False
            for u in tried:                     # (u v) is an automorphism fixing the colouring
                bu = 1 << u
                if (adj[u] & ~bv) == (adj[v] & ~bu):
                    skip = True; break
            if skip: continue
            tried.append(v)
            c2 = [2 * c + 1 for c in col]
            c2[v] -= 1
            search(refine(N, c2))
    search(refine(N, [len(x) for x in N]))
    return best[0]

def all_graphs(max_n, log):
    """levels[n] = set of canonical graphs on n vertices."""
    levels = {1: {(0,)}}
    for n in range(2, max_n + 1):
        t0 = time.time()
        new = set()
        bit = 1 << (n - 1)
        for adj in levels[n - 1]:
            deg = [bin(a).count("1") for a in adj]
            dmin = min(deg)
            forced = [u for u in range(n - 1) if deg[u] == dmin]
            for k in range(0, dmin + 2):
                if k <= dmin:
                    subsets = combinations(range(n - 1), k)
                else:                           # k = dmin+1: S must contain every min-degree vertex
                    if len(forced) > k: continue
                    rest = [u for u in range(n - 1) if deg[u] != dmin]
                    subsets = (tuple(forced) + c for c in combinations(rest, k - len(forced)))
                for S in subsets:
                    a2 = list(adj); m = 0
                    for u in S:
                        a2[u] |= bit; m |= 1 << u
                    a2.append(m)
                    new.add(canon(a2))
        levels[n] = new
        log(f"  graphs on {n} vertices: {len(new)}  ({time.time() - t0:.1f}s)")
    return levels

def is_connected(adj):
    n = len(adj)
    seen = 1; frontier = 1
    while frontier:
        nxt = 0
        f = frontier
        while f:
            b = f & -f
            nxt |= adj[b.bit_length() - 1]
            f ^= b
        frontier = nxt & ~seen
        seen |= nxt
    return seen == (1 << n) - 1

def girth(adj):
    """Length of a shortest cycle, or 0 if acyclic (BFS from every vertex)."""
    n = len(adj); best = 0
    for r in range(n):
        dist = {r: 0}; par = {r: -1}; q = [r]; i = 0
        while i < len(q):
            v = q[i]; i += 1
            if best and 2 * dist[v] + 1 >= best: break
            m = adj[v]
            while m:
                b = m & -m; u = b.bit_length() - 1; m ^= b
                if u not in dist:
                    dist[u] = dist[v] + 1; par[u] = v; q.append(u)
                elif par[v] != u:
                    c = dist[u] + dist[v] + 1
                    if not best or c < best: best = c
    return best

def unicyclic_graphs(max_n, log):
    levels = {}
    for n in range(3, max_n + 1):
        t0 = time.time()
        new = set()
        cyc = [0] * n
        for i in range(n):
            j = (i + 1) % n
            cyc[i] |= 1 << j; cyc[j] |= 1 << i
        new.add(canon(cyc))
        bit = 1 << (n - 1)
        for adj in levels.get(n - 1, ()):
            for u in range(n - 1):
                a2 = list(adj); a2[u] |= bit; a2.append(1 << u)
                new.add(canon(a2))
        levels[n] = new
        log(f"  unicyclic graphs on {n} vertices: {len(new)}  ({time.time() - t0:.1f}s)")
    return levels

def degrees(adj):
    return [bin(a).count("1") for a in adj]

def eus_key(adj, deg=None):
    deg = deg or degrees(adj)
    v = {}
    for i, a in enumerate(adj):
        a >>= i + 1; j = i + 1
        while a:
            if a & 1:
                di, dj = deg[i], deg[j]
                vec_add(v, di * di + dj * dj + di * dj)
            a >>= 1; j += 1
    return vec_key(v)

def edges(adj):
    return [(i, j) for i in range(len(adj)) for j in range(i + 1, len(adj)) if adj[i] >> j & 1]

# ---------------------------------------------------------------- closed forms
def bound_girth(n, g):
    v = {}
    if g == n:
        vec_add(v, 12, n)
    elif g == n - 1:
        vec_add(v, 12, n - 3); vec_add(v, 19, 2); vec_add(v, 13, 1)
    else:
        vec_add(v, 19, 3); vec_add(v, 12, n - 4); vec_add(v, 7, 1)
    return vec_key(v)

def degseq_girth_extremal(n, g):
    if g == n: return [2] * n
    return sorted([3, 1] + [2] * (n - 2), reverse=True)

def bound_pendant(n, p):
    q = n - p - 1
    v = {}
    vec_add(v, 3 * q * q, comb(q, 2))                     # sqrt(3)*q per clique edge
    vec_add(v, n * n - n + 1, p)
    vec_add(v, (n - 1) * (2 * n - p - 2) + q * q, q)
    return vec_key(v)

def bound_pendant_fix(n):
    """p = n-2: EUS of the double star S(n-3,1)."""
    v = {}
    vec_add(v, n * n - 3 * n + 3, n - 3); vec_add(v, 7, 1); vec_add(v, n * n - 2 * n + 4, 1)
    return vec_key(v)

def double_star_key(a, b):
    """K_2 = uv with a pendants at u and b pendants at v (a, b >= 1)."""
    v = {}
    x, y = a + 1, b + 1
    vec_add(v, x * x + x + 1, a); vec_add(v, y * y + y + 1, b); vec_add(v, x * x + y * y + x * y, 1)
    return vec_key(v)

def degseq_knp(n, p):
    return sorted([n - 1] + [n - p - 1] * (n - p - 1) + [1] * p, reverse=True)

def bound_max_girth4(n):
    m = n * n // 4
    v = {}
    vec_add(v, n * n - m, m)
    return vec_key(v)

def complete_bipartite(a, b):
    left = (1 << a) - 1; right = ((1 << b) - 1) << a
    return canon([right] * a + [left] * b)

def odd_gap_polynomial():
    """Coefficients (low -> high, in k) of n^2*(m0^2*(n^2-m0) - h(m0-1)), n = 2k+1, m0 = k(k+1)."""
    def mul(a, b):
        c = [0] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b): c[i + j] += x * y
        return c
    def add(a, b):
        L = max(len(a), len(b))
        return [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(L)]
    def scale(a, s): return [s * x for x in a]
    n = [1, 2]; m0 = [0, 1, 1]; m1 = [-1, 1, 1]
    n2 = mul(n, n); n4 = mul(n2, n2); m1_2 = mul(m1, m1)
    gap = add(add(mul(mul(n2, mul(m0, m0)), add(n2, scale(m0, -1))), scale(mul(m1_2, n4), -1)),
              scale(mul(m1_2, m1_2), 4))
    while gap and gap[-1] == 0: gap.pop()
    shifted = [0]                                  # substitute k = t + 1
    for i, x in enumerate(gap):
        term = [x]
        for _ in range(i): term = mul(term, [1, 1])
        shifted = add(shifted, term)
    return gap, shifted

# ---------------------------------------------------------------- checks
def extremum(items, want_max):
    """items: iterable of (key, payload).  Exact arg-extremum; returns (key, [payloads])."""
    best = None; who = []
    cache = {}
    for key, pay in items:
        if best is None:
            best, who = key, [pay]; continue
        if key == best:
            who.append(pay); continue
        s = cache.get(key)
        if s is None:
            s = cache[key] = vec_sign(key, best)
        if (s > 0) == want_max and s != 0:
            best, who = key, [pay]; cache = {}
    return best, who

def run(max_n, max_uni, log):
    R = {"parameters": {"max_n_all_graphs": max_n, "max_n_unicyclic": max_uni},
         "enumeration": {}, "checks": {}, "open_problem_data": {}}
    ok = True

    log("Enumerating all graphs up to isomorphism ...")
    levels = all_graphs(max_n, log)
    conn = {n: [g for g in levels[n] if is_connected(g)] for n in levels}
    for n in levels:
        e = {"graphs": len(levels[n]), "A000088": A000088[n],
             "connected": len(conn[n]), "A001349": A001349[n]}
        e["match"] = e["graphs"] == e["A000088"] and e["connected"] == e["A001349"]
        ok &= e["match"]; R["enumeration"][f"n={n}"] = e
    log("Enumerating unicyclic graphs ...")
    uni = unicyclic_graphs(max_uni, log)
    burn = unicyclic_counts_by_girth(max_uni)
    for n in uni:
        per_g = {}
        for g in uni[n]:
            gg = girth(g); per_g[gg] = per_g.get(gg, 0) + 1
        want = {g: burn[(n, g)] for g in range(3, n + 1)}
        e = {"unicyclic": len(uni[n]), "burnside_count": sum(want.values()), "A001429": A001429[n],
             "per_girth_counts": {str(g): per_g.get(g, 0) for g in range(3, n + 1)},
             "per_girth_counts_match_burnside": per_g == want}
        e["match"] = len(uni[n]) == A001429[n] == e["burnside_count"] and per_g == want
        if n <= max_n:                       # second, independent route to the same class
            alt = {g for g in conn[n] if sum(degrees(g)) == 2 * n}
            e["same_set_as_filtered_connected_graphs"] = (alt == uni[n]); e["match"] &= alt == uni[n]
        ok &= e["match"]; R["enumeration"][f"unicyclic n={n}"] = e

    # per-graph records
    def records(graphs):
        out = []
        for g in graphs:
            d = degrees(g)
            out.append((g, d, eus_key(g, d)))
        return out

    # ---- T_uni: unicyclic, order n, girth g
    log("Checking T_uni (unicyclic, fixed girth, minimum) ...")
    fails = []; cases = 0; neg_total = 0; neg_rejected = 0
    for n in sorted(uni):
        by_g = {}
        for g, d, key in records(uni[n]):
            by_g.setdefault(girth(g), []).append((key, (g, d)))
        for gg, items in sorted(by_g.items()):
            cases += 1
            mn, who = extremum(items, want_max=False)
            claim = bound_girth(n, gg)
            good = (mn == claim and len(who) == 1
                    and sorted(who[0][1], reverse=True) == degseq_girth_extremal(n, gg))
            if not good:
                fails.append({"n": n, "g": gg, "claimed": vec_str(claim), "found_min": vec_str(mn),
                              "n_minimisers": len(who), "minimiser_edges": edges(who[0][0])})
            # negative control: the closed forms of the other two cases must be rejected
            for other in {bound_girth(n, n), bound_girth(n, n - 1), bound_girth(n, 3 if n >= 5 else n)} - {claim}:
                neg_total += 1
                neg_rejected += (vec_sign(mn, other) != 0)
    R["negative_control"] = {"description": "for every (n,g) the closed forms belonging to the other girth cases are compared with the true minimum and must NOT match (smallest gap is 2*sqrt(3)+sqrt(13)-sqrt(19)-sqrt(7) ~ 0.065)",
                             "wrong_formulas_tested": neg_total, "wrong_formulas_rejected": neg_rejected,
                             "passed": neg_total == neg_rejected and neg_total > 0}
    R["checks"]["T_uni"] = {"statement": "Thm 2.3: min EUS over unicyclic graphs of order n, girth g; unique minimiser C_n / C_{n,n-1} / C_{n,g}",
                            "range": f"3 <= n <= {max_uni}, all g", "cases": cases, "failures": fails,
                            "holds": not fails}

    # ---- T_conn, L_edge, T_pend and open-problem data: connected graphs
    log("Checking T_conn, L_edge, T_pend on connected graphs ...")
    fails_c = []; cases_c = 0; fails_p = []; cases_p = 0; edge_viol = 0; edge_tests = 0
    fails_m34 = []; lem = {"a_tests": 0, "a_viol": 0, "b_tests": 0, "b_viol": 0, "c_tests": 0, "c_viol": 0,
                           "d_viol": 0, "triangle_free_graphs": 0}
    literal_fail = []
    open_g = {}; open_p = {}
    for n in range(3, max_n + 1):
        recs = records(conn[n])
        by_g = {}; by_p = {}
        for g, d, key in recs:
            gg = girth(g)
            if gg: by_g.setdefault(gg, []).append((key, (g, d)))
            by_p.setdefault(d.count(1), []).append((key, (g, d)))
            # Lemma 2.4 on every non-edge
            for i in range(n):
                for j in range(i + 1, n):
                    if not g[i] >> j & 1:
                        a2 = list(g); a2[i] |= 1 << j; a2[j] |= 1 << i
                        edge_tests += 1
                        if vec_sign(eus_key(a2), key) <= 0: edge_viol += 1
        for gg, items in sorted(by_g.items()):
            if gg == 3:                         # T_max34, girth 3: K_n
                mx3, who3 = extremum(items, want_max=True)
                kn = {}; vec_add(kn, 3 * (n - 1) ** 2, comb(n, 2))
                if not (mx3 == vec_key(kn) and len(who3) == 1 and min(who3[0][1]) == n - 1):
                    fails_m34.append({"n": n, "g": 3})
            if gg == 4:                         # T_max34, girth 4 within the connected class
                mx4, who4 = extremum(items, want_max=True)
                if not (mx4 == bound_max_girth4(n) and len(who4) == 1
                        and who4[0][0] == complete_bipartite(n // 2, n - n // 2)):
                    fails_m34.append({"n": n, "g": 4, "class": "connected, girth 4"})
            cases_c += 1
            mn, who = extremum(items, want_max=False)
            claim = bound_girth(n, gg)
            good = (mn == claim and len(who) == 1 and sum(who[0][1]) == 2 * n
                    and sorted(who[0][1], reverse=True) == degseq_girth_extremal(n, gg))
            if not good:
                fails_c.append({"n": n, "g": gg, "claimed": vec_str(claim), "found_min": vec_str(mn),
                                "n_minimisers": len(who), "minimiser_edges": edges(who[0][0])})
            mx, whox = extremum(items, want_max=True)
            open_g[f"n={n},g={gg}"] = {"max_EUS": vec_str(mx), "approx": vec_dec(mx), "n_graphs_in_class": len(items),
                                      "max_edge_count_in_class": max(sum(it[1][1]) for it in items) // 2,
                                      "maximiser_edge_counts": [sum(w[1]) // 2 for w in whox],
                                      "n_maximisers": len(whox), "maximiser_edges": [edges(w[0]) for w in whox],
                                      "maximiser_degrees": [sorted(w[1], reverse=True) for w in whox]}
        for p, items in sorted(by_p.items()):
            cases_p += 1
            mx, who = extremum(items, want_max=True)
            claim = bound_pendant(n, p)
            s = vec_sign(mx, claim)
            good = (s == 0 and len(who) == 1 and sorted(who[0][1], reverse=True) == degseq_knp(n, p))
            if not good:
                fails_p.append({"n": n, "p": p, "claimed_bound": vec_str(claim), "claimed_approx": vec_dec(claim),
                                "true_max": vec_str(mx), "true_max_approx": vec_dec(mx),
                                "bound_valid_as_inequality": s <= 0, "bound_attained": s == 0,
                                "K_{n,p}_has_p_pendants": degseq_knp(n, p).count(1) == p,
                                "n_maximisers": len(who), "maximiser_edges": [edges(w[0]) for w in who]})
            mn, whon = extremum(items, want_max=False)
            open_p[f"n={n},p={p}"] = {"min_EUS": vec_str(mn), "approx": vec_dec(mn), "n_graphs_in_class": len(items),
                                     "n_minimisers": len(whon), "minimiser_edges": [edges(w[0]) for w in whon],
                                     "minimiser_degrees": [sorted(w[1], reverse=True) for w in whon]}
        # T_max34, girth 4: ALL triangle-free graphs of order n, and every link of the proof
        tf_items = []; mantel = n * n // 4; n_mantel = 0
        for g in levels[n]:
            d = degrees(g); E = edges(g); m = len(E)
            M2 = sum(d[i] * d[j] for i, j in E)
            lem["b_tests"] += 1; lem["b_viol"] += (M2 * n * n < 4 * m ** 3)
            if any(g[i] & g[j] for i, j in E): continue           # has a triangle
            lem["triangle_free_graphs"] += 1
            lem["a_tests"] += m; lem["a_viol"] += sum(d[i] + d[j] > n for i, j in E)
            key = eus_key(g, d)
            S = sum(d[i] ** 2 + d[j] ** 2 + d[i] * d[j] for i, j in E)
            sq = lambda x: vec_key(vec_add({}, x, 1)) if x else ()
            nk = tuple((s, cc * n) for s, cc in key)               # n * EUS
            lem["c_tests"] += 1
            lem["c_viol"] += not (vec_sign(key, sq(m * S)) <= 0 and S <= m * n * n - M2
                                  and vec_sign(nk, sq(m * m * n ** 4 - 4 * m ** 4)) <= 0)
            lem["d_viol"] += (m > mantel); n_mantel += (m == mantel)
            if m: tf_items.append((key, g))
        mxt, whot = extremum(tf_items, want_max=True)
        if not (mxt == bound_max_girth4(n) and len(whot) == 1 and n_mantel == 1
                and whot[0] == complete_bipartite(n // 2, n - n // 2)):
            fails_m34.append({"n": n, "g": 4, "class": "all triangle-free graphs"})
        # literal reading of Thm 2.5 / 2.7 ("a graph", connectivity not assumed)
        for g in levels[n]:
            if is_connected(g): continue
            d = degrees(g); key = eus_key(g, d); gg = girth(g)
            if gg and vec_sign(key, bound_girth(n, gg)) < 0 and len(literal_fail) < 3:
                literal_fail.append({"n": n, "g": gg, "edges": edges(g), "EUS": vec_str(key),
                                     "claimed_lower_bound": vec_str(bound_girth(n, gg))})
    R["checks"]["T_conn"] = {"statement": "Thm 2.5: same minimum over CONNECTED graphs of order n and girth g",
                             "range": f"3 <= n <= {max_n}, all g", "cases": cases_c, "failures": fails_c,
                             "holds": not fails_c,
                             "note_literal_statement": "Thm 2.5 is printed for 'a graph'; without connectivity it is false, e.g.:",
                             "disconnected_counterexamples_to_literal_statement": literal_fail}
    R["checks"]["L_edge"] = {"statement": "Lemma 2.4: EUS(G) < EUS(G+uv) for every non-edge uv",
                             "range": f"connected graphs, 3 <= n <= {max_n}", "tests": edge_tests,
                             "violations": edge_viol, "holds": edge_viol == 0}
    gap, shifted = odd_gap_polynomial()
    poly_ok = (gap == [3, -22, 2, 63, 69, 45, 15] and all(x > 0 for x in shifted))
    for k in range(1, 2001):                    # direct exact re-evaluation, n = 2k+1 <= 4001
        nn = 2 * k + 1; m0 = k * (k + 1)
        direct = nn * nn * m0 * m0 * (nn * nn - m0) - (m0 - 1) ** 2 * nn ** 4 + 4 * (m0 - 1) ** 4
        poly_ok &= (direct == sum(cf * k ** i for i, cf in enumerate(gap)) and direct > 0)
    lem_ok = not (lem["a_viol"] or lem["b_viol"] or lem["c_viol"] or lem["d_viol"])
    R["checks"]["T_max34"] = {
        "statement": "max EUS for girth 3 is K_n; for every triangle-free graph of order n, EUS <= floor(n^2/4)*sqrt(n^2-floor(n^2/4)) with equality iff G = K_{floor(n/2),ceil(n/2)} (unique maximiser for girth 4, n >= 4)",
        "range": f"all graphs, 3 <= n <= {max_n}", "failures": fails_m34,
        "proof_links": {"(a) d_u+d_v<=n on edges of triangle-free graphs": {"tests": lem["a_tests"], "violations": lem["a_viol"]},
                        "(b) M2*n^2 >= 4 m^3, all graphs": {"tests": lem["b_tests"], "violations": lem["b_viol"]},
                        "(c) EUS^2 <= m*S <= m(m n^2 - M2) <= h(m), triangle-free graphs": {"tests": lem["c_tests"], "violations": lem["c_viol"]},
                        "(d) Mantel bound and unique extremal graph": {"violations": lem["d_viol"]},
                        "(e) odd-order polynomial gap": {"coefficients_in_k_low_to_high": gap, "after_k=t+1": shifted,
                                                        "identity_and_positivity_ok": poly_ok}},
        "triangle_free_graphs_checked": lem["triangle_free_graphs"],
        "holds": not fails_m34 and lem_ok and poly_ok}
    exp_fail = [f for f in fails_p if f["p"] == f["n"] - 2]
    other_fail = [f for f in fails_p if f["p"] != f["n"] - 2]
    R["checks"]["T_pend"] = {"statement": "Thm 2.7: max EUS over connected graphs of order n with p pendant vertices; unique maximiser K_{n,p}",
                             "range": f"3 <= n <= {max_n}, every p with a non-empty class", "cases": cases_p,
                             "holds_for_p_not_n_minus_2": not other_fail,
                             "boundary_case_p_eq_n_minus_2": exp_fail,
                             "other_failures": other_fail,
                             "bound_valid_as_inequality_everywhere": all(f["bound_valid_as_inequality"] for f in fails_p)}
    fix_fail = []
    for f in exp_fail:                      # enumeration: true max at p = n-2 equals the corrected value
        n = f["n"]
        if f["true_max"] != vec_str(bound_pendant_fix(n)) or f["n_maximisers"] != 1:
            fix_fail.append({"n": n, "source": "enumeration"})
    if len(exp_fail) != max(0, max_n - 3):  # exactly one boundary case for each n = 4..max_n
        fix_fail.append({"source": "unexpected number of boundary cases", "found": len(exp_fail)})
    fam_max_n = 300
    for n in range(4, fam_max_n + 1):       # whole family S(a,b), a+b = n-2, a >= b >= 1
        claim = bound_pendant_fix(n)
        for b in range(1, (n - 2) // 2 + 1):
            s = vec_sign(double_star_key(n - 2 - b, b), claim)
            if (b == 1 and s != 0) or (b > 1 and s >= 0):
                fix_fail.append({"n": n, "a": n - 2 - b, "b": b, "source": "family"})
    R["checks"]["T_pend_fix"] = {"statement": "p = n-2, n >= 4: unique maximiser is the double star S(n-3,1), EUS = (n-3)*sqrt(n^2-3n+3) + sqrt(7) + sqrt(n^2-2n+4)",
                                 "range": f"enumeration 4 <= n <= {max_n}; double-star family 4 <= n <= {fam_max_n}",
                                 "failures": fix_fail, "holds": not fix_fail}
    R["open_problem_data"]["open_max_girth"] = open_g
    R["open_problem_data"]["open_min_pendant"] = open_p

    # ---- chemical unicyclic maximum (resolved by Ahmad & Das 2026; data only)
    chem = {}
    for n in sorted(uni):
        items = [(k, (g, d)) for g, d, k in records(uni[n]) if max(d) <= 4]
        mx, who = extremum(items, want_max=True)
        chem[f"n={n}"] = {"max_EUS": vec_str(mx), "approx": vec_dec(mx), "n_graphs_in_class": len(items),
                          "n_maximisers": len(who), "maximiser_degrees": [sorted(w[1], reverse=True) for w in who][:4]}
    R["open_problem_data"]["chem_uni_max"] = chem

    EXPECTED = {
        "T_uni holds": R["checks"]["T_uni"]["holds"],
        "T_conn holds (connected reading)": R["checks"]["T_conn"]["holds"],
        "L_edge holds": R["checks"]["L_edge"]["holds"],
        "T_pend holds for p != n-2": R["checks"]["T_pend"]["holds_for_p_not_n_minus_2"],
        "T_pend bound valid as inequality": R["checks"]["T_pend"]["bound_valid_as_inequality_everywhere"],
        "T_pend fails exactly at p = n-2 (bound not attained)": len(exp_fail) == max(0, max_n - 3)
            and all(not f["bound_attained"] and not f["K_{n,p}_has_p_pendants"] for f in exp_fail),
        "T_pend_fix holds": R["checks"]["T_pend_fix"]["holds"],
        "negative control passed": R["negative_control"]["passed"],
        "T_max34 holds (new: maximum for girth 3 and 4)": R["checks"]["T_max34"]["holds"],
        "enumeration counts match OEIS and Burnside": ok,
    }
    R["summary"] = EXPECTED
    R["all_expected_outcomes"] = all(EXPECTED.values())
    return R

def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--max-n", type=int, default=8, help="all graphs up to this order (<= 9)")
    ap.add_argument("--max-uni", type=int, default=12, help="unicyclic graphs up to this order (<= 16)")
    ap.add_argument("--out", default="")
    ap.add_argument("--quiet", action="store_true")
    a = ap.parse_args()
    if not (3 <= a.max_n <= 9 and 3 <= a.max_uni <= 16):
        ap.error("supported ranges: 3 <= --max-n <= 9, 3 <= --max-uni <= 16")
    log = (lambda s: None) if a.quiet else (lambda s: print(s, file=sys.stderr, flush=True))
    t0 = time.time()
    R = run(a.max_n, a.max_uni, log)
    R["runtime_seconds"] = round(time.time() - t0, 1)
    R["python"] = sys.version.split()[0]
    if a.out:
        with open(a.out, "w", encoding="utf-8") as f:
            json.dump(R, f, indent=1)
    print(json.dumps({"summary": R["summary"], "all_expected_outcomes": R["all_expected_outcomes"],
                      "runtime_seconds": R["runtime_seconds"]}, indent=1))
    return 0 if R["all_expected_outcomes"] else 1

if __name__ == "__main__":
    sys.exit(main())
