from fractions import Fraction

# FORM-21073 audit. Source title: statements about decidable sets X in N that
# 'refer to the current knowledge on X' plus 'informal notions'.
# Verification: tier1_formal + adapter exact_numeric_verifier,
# criteria: 'Lean/Coq proof OR exact algebraic/numeric verification, zero approximation'.

# ---- Part 1: the criteria contain no problem-specific target -----------------
def exact_numeric_verifier_model(payload):
    # Literal model of the criteria: exact rational arithmetic, zero approximation.
    return Fraction(payload['lhs']) == Fraction(payload['rhs'])

trivial = {'lhs': '1/1', 'rhs': '1'}
print('Part 1: content-free payload accepted by exact verifier model:',
      exact_numeric_verifier_model(trivial))
print('  The spec names no statement, no encoding and no acceptance predicate,')
print('  so this payload (and an analogous Lean `True` proof) is exactly as valid')
print('  for FORM-21073 as any real attempt.')

# ---- Part 2: truth value depends on a knowledge state K, not on X alone ------
def pepin_is_prime_fermat(n):
    F = 2 ** (2 ** n) + 1
    if n == 0:
        return True  # F0 = 3 (Pepin's test needs n>=1)
    return pow(3, (F - 1) // 2, F) == F - 1

N = 12
X_prefix = [n for n in range(N) if pepin_is_prime_fermat(n)]
print('\nPart 2: X = {n : 2^(2^n)+1 prime} is decidable; X cap [0,%d) = %s' % (N, X_prefix))

# Y is a different decidable set that agrees with X on the checked prefix.
Y = {0, 1, 2, 3, 4}
assert set(X_prefix) == Y
print('  X and the finite set Y={0..4} agree on all %d exact checks.' % N)
print('  Finiteness of X is open, so no exact finite computation separates X from Y.')

# Tyszka-style statement schema: Phi(X,K) = 'if K does not imply X infinite then X finite'.
# K is a knowledge snapshot (a set of established facts); this is not a mathematical object.
def Phi(X_is_finite_truth, K):
    return (not ('X_infinite' in K)) <= X_is_finite_truth  # implication

K_2022 = {'F0..F4 prime', 'F5..F32 composite'}
K_future = K_2022 | {'X_infinite'}  # hypothetical later discovery
for truth in (True, False):
    print('  if X finite == %-5s : Phi(K_2022)=%-5s Phi(K_future)=%s' %
          (truth, Phi(truth, K_2022), Phi(truth, K_future)))
print('  Same set X, same mathematical truth, but Phi changes with K. If X is infinite,')
print('  Phi is False under K_2022 and True under K_future.')
print('  So the statement has no time-independent truth value for an exact verifier to certify.')

assert exact_numeric_verifier_model(trivial)
assert Phi(False, K_2022) is False and Phi(False, K_future) is True
print('\nRESULT: spec is non-identifiable (no target, epistemic/time-indexed predicate) and')
print('the exact_numeric adapter can be satisfied vacuously.')
