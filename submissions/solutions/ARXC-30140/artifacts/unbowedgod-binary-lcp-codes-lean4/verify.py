#!/usr/bin/env python3
"""Exact GF(2) verification for ARXC-30140. Standard library only."""

from collections import Counter
from itertools import combinations, permutations


def require(condition, label):
    if not condition:
        raise ValueError(label)


def words(rows):
    code = {0}
    for row in rows:
        code |= {x ^ row for x in code}
    return frozenset(code)


def rank(rows):
    pivots = {}
    for row in rows:
        while row:
            pivot = row.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = row
                break
            row ^= pivots[pivot]
    return len(pivots)


def basis(code):
    rows = []
    for word in sorted(code):
        if rank([*rows, word]) > len(rows):
            rows.append(word)
    require(words(rows) == code, "basis spans the supplied code")
    return tuple(rows)


def weight(x):
    return bin(x).count("1")


def dot(x, y):
    return weight(x & y) % 2


def dual(rows, n):
    return frozenset(x for x in range(1 << n) if all(dot(row, x) == 0 for row in rows))


def gram(a, b):
    return tuple(sum(dot(x, y) << i for i, y in enumerate(b)) for x in a)


def distance(code):
    # For the finite tests, this sentinel avoids taking a minimum of an empty set.
    # The optimal-security tests always have positive code dimension.
    return min((weight(x) for x in code if x), default=0)


def rref_bases(n, k):
    """Generate every unique RREF row basis by its pivot and free positions."""
    for pivots in combinations(range(n), k):
        free = [(r, j) for r, p in enumerate(pivots)
                for j in range(p + 1, n) if j not in pivots]
        for bits in range(1 << len(free)):
            rows = [1 << p for p in pivots]
            for b, (r, j) in enumerate(free):
                rows[r] |= ((bits >> b) & 1) << j
            yield tuple(rows)


def permute(x, p):
    return sum(((x >> source) & 1) << target for target, source in enumerate(p))


def construct(a, b, n):
    """Find the permutation by testing transpositions with exact elimination."""
    p = tuple(range(n))
    k = len(a)
    require(len(b) == rank(a) == rank(b) == k, "equal full row ranks")
    current = rank(gram(a, b))
    initial = current
    while current < k:
        for i, j in combinations(range(n), 2):
            candidate = list(p)
            candidate[i], candidate[j] = candidate[j], candidate[i]
            new_rank = rank(gram(a, tuple(permute(x, candidate) for x in b)))
            if new_rank > current:
                require(new_rank == current + 1, "unit rank increase under a swap")
                p, current = tuple(candidate), new_rank
                break
        else:
            return None
    return p, current - initial


def verify_pair(a, b, n):
    """Check the actual (C,D) with D = rowspan(b)^perp by word enumeration."""
    k = len(a)
    c, e = words(a), words(b)
    d = dual(b, n)
    d_rows = basis(d)
    require(rank(a) == rank(b) == k, "dimension of C and D^perp")
    require(rank(d_rows) == n - k, "rank of D")
    require(rank(gram(a, b)) == k, "nonsingular cross Gram matrix")
    require(rank((*a, *d_rows)) == n, "full rank of stacked generator matrix")
    require(len(c) == len(e) == 1 << k and len(d) == 1 << (n - k), "code sizes")
    require(c & d == {0}, "trivial intersection")
    require({x ^ y for x in c for y in d} == set(range(1 << n)), "full direct sum")
    require(dual(d_rows, n) == e, "D^perp matches the given second generator")
    return d_rows, (distance(c), distance(d), distance(e)), min(distance(c), distance(e))


def verify_small_lengths():
    count = 0
    for n in range(5):
        all_ones = (1 << n) - 1
        for k in range(n + 1):
            generators = tuple(rref_bases(n, k))
            codewords = {a: words(a) for a in generators}
            require(len(set(codewords.values())) == len(generators), "unique RREF codes")
            security = []
            for a in generators:
                c = codewords[a]
                a_dual = dual(a, n)
                for b in generators:
                    e = codewords[b]
                    b_dual = dual(b, n)
                    obstruction = all_ones in c & b_dual or all_ones in e & a_dual
                    if n:
                        # Independent of the greedy search. Try all n! possibilities
                        # and test the actual intersection as a set of words.
                        brute = any(c & dual(tuple(permute(x, p) for x in b), n) == {0}
                                    for p in permutations(range(n)))
                        require(brute == (not obstruction), "Theorem 3.4")
                        require((construct(a, b, n) is not None) == brute,
                                "greedy construction agrees with permutation search")
                    ga = rank(gram(a, b))
                    require(len(c & b_dual) == len(e & a_dual) == 1 << (k - ga),
                            "rank-nullity and equality of radical dimensions")
                    if 0 < k < n and c & b_dual == {0}:
                        security.append(min(distance(c), distance(e)))

                    # The last coordinate of each input word is the adjoined zero.
                    result = construct(a, b, n + 1)
                    require(result is not None, "Theorem 3.6")
                    p, _ = result
                    bp = tuple(permute(x, p) for x in b)
                    _, ds, sec = verify_pair(a, bp, n + 1)
                    require(ds[0] == distance(c) and ds[2] == distance(e)
                            and sec == min(distance(c), distance(e)), "padding preserves security")
                    punctured = tuple(x & all_ones for x in bp)
                    _, ds_punctured, sec_punctured = verify_pair(a, punctured, n)
                    require(ds_punctured[0] == ds[0] and ds_punctured[2] >= ds[2] - 1
                            and sec_punctured >= sec - 1, "punctured pair loses at most one")
                    count += 1
            if 0 < k < n:
                d_l = max(map(distance, codewords.values()))
                d_lcp = max(security)
                forced_hull = all(all_ones in code and all(dot(all_ones, x) == 0 for x in code)
                                  for code in codewords.values() if distance(code) == d_l)
                require(d_l - 1 <= d_lcp <= d_l, "security bounds")
                require((d_lcp == d_l - 1) == forced_hull, "Theorem 4.6")
                print(f"[{n},{k}]: d_L={d_l}, d_LCP={d_lcp}, all optimal hulls contain 1={forced_hull}")
    print(f"Exhaustive small-length verification: {count} ordered equal-dimension pairs (0 <= n <= 4)")


def verify_witness():
    a, b = (0b1111, 0b0011), (0b0011, 0b0101)
    require(construct(a, b, 4) is None, "witness needs padding")
    p, swaps = construct(a, b, 5)
    rp = tuple(permute(x, p) for x in b)
    d_rows, ds, sec = verify_pair(a, rp, 5)
    _, _, punctured_sec = verify_pair(a, tuple(x & 0b1111 for x in rp), 4)
    require((p, swaps, ds, sec, punctured_sec) ==
            ((4, 1, 2, 3, 0), 1, (2, 1, 2), 2, 1), "fixed witness certificate")

    def display(rows):
        return tuple(format(x, "05b")[::-1] for x in rows)

    print("Padded [5,2] witness (1-based input coordinate at each output):")
    print(f"  permutation={tuple(i + 1 for i in p)}, swaps={swaps}")
    print(f"  G_C={display(a)}, G_D={display(d_rows)}, G_Dperp={display(rp)}")
    print(f"  rank(G_C G_Dperp^T)=2, rank([G_C; G_D])=5, C intersection D={{0}}")
    print(f"  d(C), d(D), d(Dperp)={ds}, security={sec}, punctured security={punctured_sec}")


def verify_labelled_uniqueness():
    histogram = Counter()
    optimal_codes = set()
    for a in rref_bases(8, 4):
        require(rank(a) == 4, "[8,4] RREF rank")
        code = words(a)
        d = distance(code)
        histogram[d] += 1
        if d >= 4:
            require(255 in code and all(weight(x) % 2 == 0 for x in code),
                    "[8,4] optimal code contains 1 and is even-like")
            optimal_codes.add(code)
    require(sum(histogram.values()) == 200787 and max(histogram) == 4, "[8,4] d_L")
    require(len(optimal_codes) == histogram[4] == 30, "[8,4] labeled optimal count")
    a = (0b11111111, 0b10101010, 0b11001100, 0b11110000)
    q = (1, 0, 2, 3, 4, 5, 6, 7)
    require(words(a) in optimal_codes and words(tuple(permute(x, q) for x in a))
            in optimal_codes and words(a) != words(tuple(permute(x, q) for x in a)),
            "distinct coordinate-labeled optimal codes")
    orbit = {frozenset(permute(x, p) for x in words(a)) for p in permutations(range(8))}
    require(orbit == optimal_codes, "all 30 are coordinate-equivalent")
    # No optimal/optimal pairing can be an LCP since the 30 codes have 1 in their hulls.
    # The transposition-and-puncture construction exhibits security at least 3.
    p, _ = construct(a, a, 9)
    punctured = tuple(permute(x, p) & 255 for x in a)
    d_rows, ds, sec = verify_pair(a, punctured, 8)
    require(d_rows == (1, 30, 106, 172), "[8,4] published generator for D")
    require(ds == (4, 1, 3) and sec == 3, "[8,4] LCP of security 3")
    print("[8,4]: 200787 labeled codes, d_L=4, 30 labeled optima in one permutation orbit, d_LCP=3")


if __name__ == "__main__":
    verify_witness()
    verify_small_lengths()
    verify_labelled_uniqueness()
    print("PASS")
