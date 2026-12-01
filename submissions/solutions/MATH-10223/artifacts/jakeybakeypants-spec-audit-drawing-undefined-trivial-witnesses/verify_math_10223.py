from math import isqrt
from itertools import combinations

# Audit of MATH-10223 (Harborth's conjecture).
# The statement 'every planar graph can be drawn with integer edge lengths' never defines
# 'drawn': straight-line? non-crossing? distinct vertices? positive lengths? simple graph?
# A literal integer-length-only checker therefore accepts trivial witnesses, including for
# NON-planar graphs, so the claim is vacuous or false. The real conjecture needs a strict checker.

def d2(p, q):
    return (p[0]-q[0])**2 + (p[1]-q[1])**2

def is_int_len(p, q):
    s = d2(p, q)
    r = isqrt(s)
    return r*r == s

def naive_ok(edges, pos):
    # literal reading of the spec: only 'integer edge lengths' (zero allowed, no planarity check)
    return all(is_int_len(pos[u], pos[v]) for u, v in edges)

def cross(o, a, b):
    return (a[0]-o[0])*(b[1]-o[1]) - (a[1]-o[1])*(b[0]-o[0])

def on_seg(p, a, b):
    return (cross(a, b, p) == 0 and min(a[0], b[0]) <= p[0] <= max(a[0], b[0])
            and min(a[1], b[1]) <= p[1] <= max(a[1], b[1]))

def seg_intersect(a, b, c, d):
    o1, o2, o3, o4 = cross(a, b, c), cross(a, b, d), cross(c, d, a), cross(c, d, b)
    if ((o1 > 0 and o2 < 0) or (o1 < 0 and o2 > 0)) and ((o3 > 0 and o4 < 0) or (o3 < 0 and o4 > 0)):
        return True
    return on_seg(c, a, b) or on_seg(d, a, b) or on_seg(a, c, d) or on_seg(b, c, d)

def strict_ok(edges, pos):
    # proper planar straight-line drawing with positive integer edge lengths
    n = len(pos)
    if len(set(pos)) != n:
        return False, 'coincident vertices'
    for u, v in edges:
        if not is_int_len(pos[u], pos[v]) or d2(pos[u], pos[v]) == 0:
            return False, 'non-integer or zero length'
    for w in range(n):
        for u, v in edges:
            if w not in (u, v) and on_seg(pos[w], pos[u], pos[v]):
                return False, 'vertex %d lies on edge (%d,%d)' % (w, u, v)
    for (a, b), (c, d) in combinations(edges, 2):
        shared = {a, b} & {c, d}
        if shared:
            continue  # overlap of adjacent edges is caught by the vertex-on-edge test
        if seg_intersect(pos[a], pos[b], pos[c], pos[d]):
            return False, 'edges (%d,%d),(%d,%d) intersect' % (a, b, c, d)
    return True, 'ok'

def K(n):
    return list(combinations(range(n), 2))

print('=== Witness 1: K5 (NON-planar) collinear on integer points ===')
k5 = K(5)
pos = [(i, 0) for i in range(5)]
print('naive checker accepts K5:', naive_ok(k5, pos))
print('strict checker:', strict_ok(k5, pos))

print('=== Witness 2: K_{3,3} (NON-planar) collinear ===')
k33 = [(i, 3+j) for i in range(3) for j in range(3)]
pos = [(i, 0) for i in range(6)]
print('naive accepts K33:', naive_ok(k33, pos))
print('strict:', strict_ok(k33, pos))

print('=== Witness 3: zero-length collapse, planar K4, all vertices at origin ===')
k4 = K(4)
pos = [(0, 0)] * 4
print('naive accepts:', naive_ok(k4, pos))
print('strict:', strict_ok(k4, pos))

print('=== Witness 4: crossing drawing of C4 on 3x4 rectangle, edges are the 5-5 diagonals ===')
c4_bowtie = [(0, 2), (2, 1), (1, 3), (3, 0)]
rect = [(0, 0), (3, 0), (3, 4), (0, 4)]
print('naive accepts crossed drawing:', naive_ok(c4_bowtie, rect))
print('strict:', strict_ok(c4_bowtie, rect))

print('=== Control: genuinely valid drawings pass strict checker ===')
c4 = [(0, 1), (1, 2), (2, 3), (3, 0)]
print('C4 on 3x4 rectangle, strict:', strict_ok(c4, rect))
tri = [(0, 1), (1, 2), (0, 2)]
print('3-4-5 triangle, strict:', strict_ok(tri, [(0, 0), (3, 0), (0, 4)]))

print('=== Finite-verifier gap ===')
print('Any finite exact_numeric_verifier checks one graph at a time; the universal claim over infinitely many planar graphs has no payload format in the spec.')

assert naive_ok(k5, [(i, 0) for i in range(5)])
assert not strict_ok(k5, [(i, 0) for i in range(5)])[0]
assert naive_ok(k4, [(0, 0)] * 4) and not strict_ok(k4, [(0, 0)] * 4)[0]
assert naive_ok(c4_bowtie, rect) and not strict_ok(c4_bowtie, rect)[0]
assert strict_ok(c4, rect)[0]
print('RESULT: the literal spec is satisfied by degenerate/non-planar witnesses; strict definition required.')
