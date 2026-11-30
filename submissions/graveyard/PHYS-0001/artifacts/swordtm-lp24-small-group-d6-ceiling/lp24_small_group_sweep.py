#!/usr/bin/env python3
"""PHYS-0001 dead-end reproduction: (2,4) lifted-product CSS codes over groups of order <= 26.

Code family (check weight 6, rate >= 0.2 by counting): for a finite group G (|G| = M) and 2x4
base matrices A, B with single group elements as entries, qubits are block1 (i,j,x), i,j in 0..3,
and block2 (r,s,x), r,s in 0..1, x in G (n = 20M).
  X check (r,j,g): block1 (i,j, A[r][i] g) for all i ; block2 (r,s, g B[s][j]^-1) for all s
  Z check (i,s,h): block1 (i,j, h B[s][j]) for all j ; block2 (r,s, A[r][i]^-1 h) for all r
These commute (overlap 0 or 2), each check has weight 4+2 = 6, and k >= 20M - 16M = 4M.

For each group, SAMPLES random base pairs (fixed seed, row 0 and column 0 normalised to the
identity, 4-cycle-free protographs) are drawn and the EXACT distance is computed with a complete
branch-on-unsatisfied-check search (see LogicalSearch). The script also records whether the
minimum-weight logical lies inside a single block-1 slice (fixed i for X-logicals), i.e. is a
cycle of the 4-regular bipartite graph on 2M vertices defined by R(B).

Why d <= 6 is expected: that graph is 4-regular and bipartite on 2M vertices; the bipartite Moore
bound gives girth >= 8 only if 2M >= 2(1+3+9+27) = 80, i.e. M >= 40. For M <= 26 it has a cycle of
length <= 6, giving a weight <= 6 vector in ker H_Z on one block-1 slice. The sweep checks, code by
code, that such a vector is a non-trivial logical.

Usage: python lp24_small_group_sweep.py [samples_per_group] [out.json]
Python 3.10+, no dependencies.
"""
from __future__ import annotations
import itertools, json, math, random, sys, time


# ---------- groups (multiplication tables from permutation generators) ----------
def close(gens):
    n = len(gens[0]); I = tuple(range(n))
    els = [I]; idx = {I: 0}; i = 0
    while i < len(els):
        g = els[i]; i += 1
        for s in gens:
            h = tuple(g[s[x]] for x in range(n))
            if h not in idx:
                idx[h] = len(els); els.append(h)
    mul = [[idx[tuple(a[b[x]] for x in range(n))] for b in els] for a in els]
    inv = [row.index(0) for row in mul]
    return mul, inv


def cyc(n):
    return tuple((i + 1) % n for i in range(n))


def direct(g1, n1, g2, n2):
    return ([tuple(list(g) + [n1 + i for i in range(n2)]) for g in g1] +
            [tuple(list(range(n1)) + [n1 + g[i] for i in range(n2)]) for g in g2])


def metacyclic(m, k, r):
    pts = [(a, b) for a in range(m) for b in range(k)]
    ix = {p: i for i, p in enumerate(pts)}
    def lm(e):
        a1, b1 = e
        return tuple(ix[((a1 + pow(r, b1, m) * a2) % m, (b1 + b2) % k)] for (a2, b2) in pts)
    return [lm((1, 0)), lm((0, 1))]


def group_library(lo, hi):
    lib = []
    def add(name, gens):
        mul, inv = close(gens)
        if lo <= len(mul) <= hi:
            lib.append((name, mul, inv))
    for m in range(2, hi + 1):
        add(f"C{m}", [cyc(m)])
    for a in range(2, hi + 1):
        for b in range(a, hi // a + 1):
            add(f"C{a}xC{b}", direct([cyc(a)], a, [cyc(b)], b))
    for a, b, c in itertools.product(range(2, 6), repeat=3):
        if a <= b <= c and a * b * c <= hi:
            add(f"C{a}xC{b}xC{c}", direct(direct([cyc(a)], a, [cyc(b)], b), a + b, [cyc(c)], c))
    for m in range(3, hi + 1):
        for k in range(2, hi // m + 1):
            for r in range(2, m):
                if pow(r, k, m) == 1 and math.gcd(r, m) == 1:
                    add(f"C{m}:C{k}(r{r})", metacyclic(m, k, r))
    s3 = [(1, 2, 0), (1, 0, 2)]; a4 = [(1, 2, 0, 3), (1, 0, 3, 2)]
    add("A4", a4); add("S4", [(1, 2, 3, 0), (1, 0, 2, 3)])
    add("S3xC3", direct(s3, 3, [cyc(3)], 3)); add("S3xC4", direct(s3, 3, [cyc(4)], 4))
    add("A4xC2", direct(a4, 4, [cyc(2)], 2)); add("D4xC3", direct([(1, 2, 3, 0), (3, 2, 1, 0)], 4, [cyc(3)], 3))
    pts = [(a, b) for a in range(3) for b in range(3) if (a, b) != (0, 0)]
    mat = lambda m: tuple(pts.index(((m[0]*a + m[1]*b) % 3, (m[2]*a + m[3]*b) % 3)) for (a, b) in pts)
    add("SL(2,3)", [mat((1, 1, 0, 1)), mat((1, 0, 1, 1))])
    add("Q8", [mat((0, 1, 2, 0)), mat((1, 1, 1, 2))])
    seen, out = set(), []
    for g in lib:
        if g[0] not in seen:
            seen.add(g[0]); out.append(g)
    return out


# ---------- code ----------
def lp_code(mul, inv, A, B):
    M = len(mul)
    q1 = lambda i, j, x: (i * 4 + j) * M + x
    q2 = lambda r, s, x: 16 * M + (r * 2 + s) * M + x
    hx, hz = [], []
    for r in range(2):
        for j in range(4):
            for g in range(M):
                m = 0
                for i in range(4): m ^= 1 << q1(i, j, mul[A[r][i]][g])
                for s in range(2): m ^= 1 << q2(r, s, mul[g][inv[B[s][j]]])
                hx.append(m)
    for i in range(4):
        for s in range(2):
            for h in range(M):
                m = 0
                for j in range(4): m ^= 1 << q1(i, j, mul[h][B[s][j]])
                for r in range(2): m ^= 1 << q2(r, s, mul[inv[A[r][i]]][h])
                hz.append(m)
    return 20 * M, hx, hz


def echelon(vs):
    basis = {}
    for v in vs:
        while v:
            b = basis.get(v.bit_length() - 1)
            if b is None:
                basis[v.bit_length() - 1] = v; break
            v ^= b
    return basis


def reduce(v, basis):
    while v:
        b = basis.get(v.bit_length() - 1)
        if b is None:
            return v
        v ^= b
    return 0


class LogicalSearch:
    """Complete search for x with check_rows.x = 0, x not in span(stab_rows), |x| <= w.
    Let x* be a minimum-weight logical and q0 = min supp(x*). Starting from S = {q0}, pick the
    first unsatisfied check c; |x* ∩ c| is even, so x* has a qubit of c outside S (and > q0).
    Branching over those keeps one path with S ⊆ x*. When S has zero syndrome, S ⊆ x* is a
    codeword; if S != x*, either S or x* + S is a lighter logical, contradicting minimality.
    So the path reaches S = x*, and the search finds a logical of weight <= w iff one exists."""

    def __init__(self, n, check_rows, stab_rows):
        self.n = n
        self.checks = [[q for q in range(n) if (row >> q) & 1] for row in check_rows]
        self.qchecks = [[] for _ in range(n)]
        for c, qs in enumerate(self.checks):
            for q in qs: self.qchecks[q].append(c)
        self.maxdeg = max(len(x) for x in self.qchecks)
        self.basis = echelon(stab_rows)

    def find(self, w):
        par = [0] * len(self.checks)
        for q0 in range(self.n):
            for c in self.qchecks[q0]: par[c] ^= 1
            res = self._dfs(q0, 1 << q0, 1, w, par)
            for c in self.qchecks[q0]: par[c] ^= 1
            if res: return res
        return None

    def _dfs(self, q0, S, size, w, par):
        touched = sorted({c for q in self._bits(S) for c in self.qchecks[q]})
        uns = [c for c in touched if par[c]]
        if not uns:
            return S if reduce(S, self.basis) else None
        if size >= w or len(uns) > self.maxdeg * (w - size):
            return None
        for q in self.checks[uns[0]]:
            if q <= q0 or (S >> q) & 1: continue
            for cc in self.qchecks[q]: par[cc] ^= 1
            r = self._dfs(q0, S | (1 << q), size + 1, w, par)
            for cc in self.qchecks[q]: par[cc] ^= 1
            if r: return r
        return None

    @staticmethod
    def _bits(S):
        while S:
            yield (S & -S).bit_length() - 1
            S &= S - 1


def min_logical(n, chk, stab, wmax):
    L = LogicalSearch(n, chk, stab)
    for w in range(1, wmax + 1):
        x = L.find(w)
        if x: return x
    return None


def single_slice(x, M):
    """True if x lies inside block1 slice (i, ., .) for one i (X-type cycle of R(B))."""
    qs = list(LogicalSearch._bits(x))
    return all(q < 16 * M for q in qs) and len({q // (4 * M) for q in qs}) == 1


def girth4_free(mul, inv, A):
    a = [mul[inv[A[0][i]]][A[1][i]] for i in range(4)]
    b = [mul[A[1][i]][inv[A[0][i]]] for i in range(4)]
    return len(set(a)) == 4 and len(set(b)) == 4


def main():
    samples = int(sys.argv[1]) if len(sys.argv) > 1 else 50
    out = sys.argv[2] if len(sys.argv) > 2 else "lp24_small_group_sweep.json"
    report = {"family": "(2,4) lifted product, check weight 6, n = 20|G|", "samples_per_group": samples,
              "seed": "random.Random(1000 + group_index)", "groups": []}
    t0 = time.time()
    overall_max = 0
    for gi, (name, mul, inv) in enumerate(group_library(12, 26)):
        M = len(mul); rng = random.Random(1000 + gi)
        dist_hist, slice_hits, rate_min, done = {}, 0, 1.0, 0
        while done < samples:
            A = [[0] * 4, [0] + [rng.randrange(M) for _ in range(3)]]
            B = [[0] * 4, [0] + [rng.randrange(M) for _ in range(3)]]
            if not (girth4_free(mul, inv, A) and girth4_free(mul, inv, B)):
                continue
            n, hx, hz = lp_code(mul, inv, A, B)
            assert all((a & b).bit_count() % 2 == 0 for a in hx for b in hz)
            assert max(r.bit_count() for r in hx + hz) <= 6
            k = n - len(echelon(hx)) - len(echelon(hz))
            rate_min = min(rate_min, k / n)
            xl = min_logical(n, hz, hx, 7)   # X-type logicals (commute with Z checks)
            zl = min_logical(n, hx, hz, 7)
            ws = [v.bit_count() for v in (xl, zl) if v]
            d = min(ws) if ws else 8         # 8 means ">= 8"
            dist_hist[d] = dist_hist.get(d, 0) + 1
            if xl and xl.bit_count() == d and single_slice(xl, M):
                slice_hits += 1
            done += 1
        overall_max = max(overall_max, max(dist_hist))
        row = {"group": name, "order": M, "n": 20 * M, "codes": samples, "min_rate": round(rate_min, 4),
               "exact_distance_histogram": dict(sorted(dist_hist.items())),
               "min_weight_X_logical_in_single_R(B)_slice": slice_hits}
        report["groups"].append(row)
        print(json.dumps(row), flush=True)
    report["max_distance_found"] = overall_max
    report["seconds"] = round(time.time() - t0, 1)
    json.dump(report, open(out, "w"), indent=1)
    print("max distance over all sampled codes:", overall_max, "(8 would mean >= 8)")


if __name__ == "__main__":
    main()
