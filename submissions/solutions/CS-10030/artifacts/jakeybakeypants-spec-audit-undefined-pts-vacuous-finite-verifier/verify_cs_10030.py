import sys
from functools import lru_cache
sys.setrecursionlimit(10000)

# Untyped de Bruijn lambda terms: ('v',i) | ('l',body) | ('a',f,x)
def shift(t, d, c=0):
    k = t[0]
    if k == 'v':
        return ('v', t[1] + d) if t[1] >= c else t
    if k == 'l':
        return ('l', shift(t[1], d, c + 1))
    return ('a', shift(t[1], d, c), shift(t[2], d, c))

def subst(t, j, s):
    k = t[0]
    if k == 'v':
        return s if t[1] == j else t
    if k == 'l':
        return ('l', subst(t[1], j + 1, shift(s, 1)))
    return ('a', subst(t[1], j, s), subst(t[2], j, s))

def beta(t):
    return shift(subst(t[1][1], 0, shift(t[2], 1)), -1)

def steps(t):
    # all one-step reducts, leftmost-outermost redex first
    k = t[0]
    if k == 'a':
        if t[1][0] == 'l':
            yield beta(t)
        for r in steps(t[1]):
            yield ('a', r, t[2])
        for r in steps(t[2]):
            yield ('a', t[1], r)
    elif k == 'l':
        for r in steps(t[1]):
            yield ('l', r)

def wn(t, limit=2000):
    # normal-order strategy is normalizing, so WN <=> it terminates
    for _ in range(limit):
        nxt = next(steps(t), None)
        if nxt is None:
            return True
        t = nxt
    return False

def sn(t, stack, memo, depth=0):
    # exact: a cycle in the reduction graph is a proof of non-SN
    if t in memo:
        return True
    if t in stack:
        return False
    if depth > 400:
        raise RuntimeError('depth cap')
    stack.add(t)
    ok = True
    for r in steps(t):
        if not sn(r, stack, memo, depth + 1):
            ok = False
            break
    stack.discard(t)
    if ok:
        memo.add(t)
    return ok

@lru_cache(None)
def terms(n, d):
    out = []
    if n == 1:
        return tuple(('v', i) for i in range(d))
    for b in terms(n - 1, d + 1):
        out.append(('l', b))
    for na in range(1, n - 1):
        for f in terms(na, d):
            for x in terms(n - 1 - na, d):
                out.append(('a', f, x))
    return tuple(out)

# ---- Part 1: an 'exact, zero-approximation' finite verification that passes vacuously ----
total = 0
bad = 0
wn_count = 0
memo = set()
for n in range(1, 9):
    for t in terms(n, 0):
        total += 1
        w = wn(t)
        s = sn(t, set(), memo)
        wn_count += w
        if w and not s:
            bad += 1
print('Part 1: closed untyped terms of size<=8 checked exhaustively:', total)
print('  weakly normalizing:', wn_count, '| WN-but-not-SN:', bad)
print('  => exhaustive exact check of "WN implies SN" PASSES (zero exceptions) yet says nothing about PTSs')
assert bad == 0 and wn_count == total

# ---- Part 2: same predicate on pre-terms is trivially FALSE one size-step later ----
omega = ('l', ('a', ('v', 0), ('v', 0)))
Omega = ('a', omega, omega)
K_I = ('l', ('l', ('v', 0)))          # lambda x. lambda y. y
t = ('a', K_I, Omega)                  # (lambda x y. y) Omega
print('Part 2: size(Omega)=9; size((\\x y.y) Omega) =', 1 + 3 + 9)
w = wn(t)
s = sn(t, set(), set())
print('  WN:', w, '| SN:', s)
assert w and not s
print('  => if a formalizer reads "weakly normalizing" at the pre-term level (spec never defines')
print('     PTS, typability, WN-of-a-system, beta vs beta-eta), WN does NOT imply SN, giving a')
print('     trivial "disproof" of a different statement; the spec cannot distinguish it from the real conjecture.')
print('  Also: statement quantifies over ALL specifications (S,A,R) - an infinite class - while the adapter')
print('  is exact_numeric_verifier, which can only check finitely many instances (Part 1).')
