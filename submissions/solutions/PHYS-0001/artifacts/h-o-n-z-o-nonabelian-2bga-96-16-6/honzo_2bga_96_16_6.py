"""Reproduce the [[96,16,6]] non-abelian two-block group-algebra (2BGA) code for PHYS-0001.
Group G = C12 x| C4 = <x, y | x^12 = y^4 = 1, y x y^-1 = x^5>, |G| = 48, element (i, j) = x^i y^j indexed j*12 + i.
a = {1, x^2 y^2, x^7 y^3} (indices 0, 26, 43), b = {1, x^8 y^2, x^4 y^3} (indices 0, 32, 40).
H_X = [L(a) | R(b)], H_Z = [R(b)^T | L(a)^T]; left and right regular actions commute, so H_X H_Z^T = 0.
Run: python honzo_2bga_96_16_6.py  -> writes bb96_16_6.json (verifier payload). Search code included below."""
import random, sys, json, itertools, math


# ---------- groups: metacyclic C_m x| C_k with y x y^-1 = x^r  (r^k = 1 mod m) ----------
def metacyclic(m, k, r):
    # element (i, j) = x^i y^j ; (x^i y^j)(x^p y^q) = x^(i + r^j p) y^(j+q)
    elems = [(i, j) for j in range(k) for i in range(m)]
    idx = {e: t for t, e in enumerate(elems)}
    rp = [pow(r, j, m) for j in range(k)]
    N = len(elems)
    mul = [[0] * N for _ in range(N)]
    for s, (i, j) in enumerate(elems):
        for t, (p, q) in enumerate(elems):
            mul[s][t] = idx[((i + rp[j] * p) % m, (j + q) % k)]
    return mul


def groups(min_order, max_order):
    out = []
    for N in range(min_order, max_order + 1):
        for k in range(2, N):
            if N % k:
                continue
            m = N // k
            if m < 3:
                continue
            for r in range(2, m):
                if math.gcd(r, m) != 1 or pow(r, k, m) != 1:
                    continue
                out.append((f"C{m}:C{k}[r={r}]", (m, k, r)))
    return out


# ---------- GF(2) linear algebra on int bitrows ----------
def rank(rows):
    piv = {}
    r = 0
    for v in rows:
        while v:
            h = v.bit_length() - 1
            if h in piv:
                v ^= piv[h]
            else:
                piv[h] = v
                r += 1
                break
    return r


def reduce_basis(rows):
    piv = {}
    for v in rows:
        while v:
            h = v.bit_length() - 1
            if h in piv:
                v ^= piv[h]
            else:
                piv[h] = v
                break
    return piv


def in_span(v, piv):
    while v:
        h = v.bit_length() - 1
        if h not in piv:
            return False
        v ^= piv[h]
    return True


def nullspace(rows, n):
    # returns basis of {x : r.x = 0 for all rows}
    piv = {}  # pivot col -> row (fully reduced)
    for v in rows:
        for c, w in piv.items():
            if (v >> c) & 1:
                v ^= w
        if not v:
            continue
        c = v.bit_length() - 1
        for c2 in list(piv):
            if (piv[c2] >> c) & 1:
                piv[c2] ^= v
        piv[c] = v
    free = [c for c in range(n) if c not in piv]
    basis = []
    for f in free:
        x = 1 << f
        for c, w in piv.items():
            if (w >> f) & 1:
                x |= 1 << c
        basis.append(x)
    return basis


def build(mul, a, b):
    N = len(mul)
    # L(a): row g has ones at columns a_i * g ; R(b): row g has ones at g * b_i
    LA = [sum(1 << mul[ai][g] for ai in a) for g in range(N)]
    RB = [sum(1 << mul[g][bi] for bi in b) for g in range(N)]
    # transposes
    LAt = [0] * N
    RBt = [0] * N
    for g in range(N):
        for c in range(N):
            if (LA[g] >> c) & 1:
                LAt[c] |= 1 << g
            if (RB[g] >> c) & 1:
                RBt[c] |= 1 << g
    HX = [LA[g] | (RB[g] << N) for g in range(N)]
    HZ = [RBt[g] | (LAt[g] << N) for g in range(N)]
    return HX, HZ


def dist_ub(HX, HZ, n, trials, rng):
    """Upper bound on min(dX,dZ) via random column permutations (information sets)."""
    best = n
    for check, stab in ((HZ, HX), (HX, HZ)):
        stab_piv = reduce_basis(stab)
        for _ in range(trials):
            perm = list(range(n))
            rng.shuffle(perm)
            inv = [0] * n
            for i, p in enumerate(perm):
                inv[p] = i
            prow = [sum(1 << inv[c] for c in range(n) if (r >> c) & 1) for r in check]
            for x in nullspace(prow, n):
                w = bin(x).count("1")
                if w >= best:
                    continue
                orig = sum(1 << perm[i] for i in range(n) if (x >> i) & 1)
                if not in_span(orig, stab_piv):
                    best = w
            if best <= 2:
                return best
    return best


def main():
    seed, samples, lo, hi = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    rng = random.Random(seed)
    results = []
    for name, (m, k, r) in groups(lo, hi):
        mul = metacyclic(m, k, r)
        N = len(mul)
        n = 2 * N
        seen = set(); nq = 0; best = 0
        for _ in range(samples):
            a = tuple(sorted([0] + rng.sample(range(1, N), 2)))
            b = tuple(sorted([0] + rng.sample(range(1, N), 2)))
            if (a, b) in seen:
                continue
            seen.add((a, b))
            HX, HZ = build(mul, a, b)
            kk = n - rank(HX) - rank(HZ)
            if kk / n < 0.15:
                continue
            nq += 1
            d = dist_ub(HX, HZ, n, 8, rng)
            best = max(best, d)
            if d >= 6:
                d = dist_ub(HX, HZ, n, 60, rng)
            if d >= 6:
                rec = dict(group=name, m=m, k_=k, r=r, a=a, b=b, n=n, k=kk, d_ub=d)
                print(json.dumps(rec), flush=True)
                results.append(rec)
        print(name, 'n', n, 'rate-ok', nq, 'best_ub', best, file=sys.stderr, flush=True)
    print("DONE", len(results), file=sys.stderr)


if False:
    main()
m, k, r = 12, 4, 5
a, b = (0, 26, 43), (0, 32, 40)
mul = metacyclic(m, k, r); N = len(mul); n = 2 * N
HX, HZ = build(mul, a, b)
row = lambda v: [(v >> c) & 1 for c in range(n)]
payload = {
  "name": "Non-abelian two-block group-algebra code [[96,16,6]] over C12 x| C4 (y x y^-1 = x^5)",
  "max_weight_limit": 6,
  "claimed_distance": 6,
  "H_X": [row(v) for v in HX],
  "H_Z": [row(v) for v in HZ],
}
json.dump(payload, open('bb96_16_6.json', 'w'))
print('ok', n, len(HX))
