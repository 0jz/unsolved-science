#!/usr/bin/env python3
"""Certify a lower bound on the distance of a CSS code given as a PHYS-0001 payload.

For each sector (X logicals: x with H_Z x = 0, x not in rowspace(H_X); Z logicals: swap roles),
it lists EVERY nonzero kernel vector of weight <= W by meet-in-the-middle on syndromes:
x = u + v with |u| <= ceil(W/2), |v| <= floor(W/2). Every such x is tested for membership in the
stabilizer row space. If none is a logical, the sector distance is > W (exact, no sampling).
Usage: python certify_distance.py payload.json W
"""
import itertools, json, sys

def ints(M): return [sum(1 << i for i, v in enumerate(r) if v) for r in M]

def echelon(vs):
    b = {}
    for v in vs:
        while v:
            h = v.bit_length() - 1
            if h in b: v ^= b[h]
            else: b[h] = v; break
    return b

def in_span(v, b):
    while v:
        h = v.bit_length() - 1
        if h not in b: return False
        v ^= b[h]
    return True

def sector(checks, stabs, n, W):
    col = [sum(1 << r for r, row in enumerate(checks) if (row >> c) & 1) for c in range(n)]  # syndrome of e_c
    span = echelon(stabs)
    a, b = (W + 1) // 2, W // 2
    table = {}
    for w in range(a + 1):
        for S in itertools.combinations(range(n), w):
            s = 0; x = 0
            for c in S: s ^= col[c]; x |= 1 << c
            table.setdefault(s, []).append(x)
    found = []
    for w in range(b + 1):
        for S in itertools.combinations(range(n), w):
            s = 0; y = 0
            for c in S: s ^= col[c]; y |= 1 << c
            for x in table.get(s, ()):
                z = x ^ y
                if z and z.bit_count() <= W and not in_span(z, span):
                    found.append(z)
    return min((z.bit_count() for z in found), default=None)

if __name__ == "__main__":
    p = json.load(open(sys.argv[1])); W = int(sys.argv[2])
    hx, hz = ints(p["H_X"]), ints(p["H_Z"]); n = len(p["H_X"][0])
    dx = sector(hz, hx, n, W); dz = sector(hx, hz, n, W)
    print(json.dumps({"n": n, "searched_weight_max": W, "min_X_logical_weight_found": dx, "min_Z_logical_weight_found": dz,
                      "certified_distance_lower_bound": (W + 1) if dx is None and dz is None else None}))
