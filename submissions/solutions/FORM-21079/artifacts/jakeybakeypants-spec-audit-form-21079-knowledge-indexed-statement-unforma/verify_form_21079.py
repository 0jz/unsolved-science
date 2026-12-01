import time

T0 = time.time()


def fermat_index_in_X(n):
    # X = {n : 2^(2^n)+1 is prime}. Decidable; exact via Pepin test for n>=1.
    F = 2 ** (2 ** n) + 1
    if n == 0:
        return True  # F_0 = 3
    return pow(3, (F - 1) // 2, F) == F - 1


BMAX = 11
member = [fermat_index_in_X(n) for n in range(BMAX + 1)]


def X_snapshot(B):
    return tuple(n for n in range(B + 1) if member[n])


BIG = 2 ** 20


def W_snapshot(B):
    # W = X union {2^20}: also decidable, differs from X only far beyond any feasible search
    s = set(X_snapshot(min(B, BMAX)))
    if B >= BIG:
        s.add(BIG)
    return tuple(sorted(s))


print('Exact Pepin results, X-members among n<=%d: %s' % (BMAX, X_snapshot(BMAX)))
assert X_snapshot(BMAX) == (0, 1, 2, 3, 4)

# 1. The claim 'largest known element of X is 4' is indexed by a knowledge bound B.
# Its truth value is a function of (X, B), not of X alone.
print('\nClaim C: largest element of X known at knowledge-bound B equals 4')
for B in (3, 4, 8, 11):
    k = X_snapshot(B)
    print('  B=%2d known=%s  C=%s' % (B, k, max(k) == 4))
assert max(X_snapshot(3)) == 3 and max(X_snapshot(11)) == 4

# 2. Two distinct decidable sets are indistinguishable by every exact bounded check
for B in range(0, BMAX + 1):
    assert X_snapshot(B) == W_snapshot(B)
print('\nX and W = X u {2^20} give IDENTICAL exact certificates for every B<=%d' % BMAX)
print('  but max(X)=4 while max(W)=2^20=%d, so any "current knowledge" claim cannot separate them' % BIG)
assert X_snapshot(BMAX) == W_snapshot(BMAX)
assert max(W_snapshot(BIG)) != max(X_snapshot(BMAX))

# 3. Same claim text, different verdicts depending on snapshot (verifier is time-dependent)
verdict_now = max(X_snapshot(11)) == 4
verdict_later_for_W = max(W_snapshot(BIG)) == 4
print('\nSame claim text, verdict at B=11: %s; verdict for W at B=2^20: %s' % (verdict_now, verdict_later_for_W))
assert verdict_now != verdict_later_for_W

# 4. Trivial gaming: a finite or empty X makes every knowledge-indexed claim vacuously
# provable with an exact check, so a formal proof of a different statement can pass.
EMPTY = ()
print('\nTrivial X = empty set: claim "no element of X is known above 4" is vacuously %s' % (len([n for n in EMPTY if n > 4]) == 0))
assert len([n for n in EMPTY if n > 4]) == 0

print('\nCONCLUSION: the target is a function of (X, knowledge state), not a fixed formal proposition.')
print('tier1_formal / exact_numeric_verifier has no well-defined statement to check; elapsed %.2fs' % (time.time() - T0))
