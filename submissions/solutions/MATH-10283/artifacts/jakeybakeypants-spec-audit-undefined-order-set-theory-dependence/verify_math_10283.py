import math

# ---------------------------------------------------------------
# Part 1: the 'universality spectrum' is not a ZFC-absolute object.
# Standard fact: if lam is regular and lam^{<lam} = lam, every countable
# first-order theory has a saturated model of size lam, and a saturated
# model is universal. So lam is certainly in every countable theory's spectrum.
# We evaluate lam^{<lam} for lam = aleph_n using Hausdorff's formula
#   aleph_n^{aleph_m} = max(aleph_n, 2^{aleph_m}) for m < n,
# in two models of cardinal arithmetic, where 2^{aleph_j} = aleph_{j+k}
# for all finite j (k=1 is GCH; k=2 is a consistent Easton-type model).
# ---------------------------------------------------------------
def idx_pow_less(n, k):
    # index m such that aleph_n^{<aleph_n} = aleph_m
    if n == 0:
        return 0  # aleph_0^{<aleph_0} = aleph_0
    return max(n, (n - 1) + k)

N = list(range(0, 9))

def guaranteed(k):
    return [n for n in N if idx_pow_less(n, k) == n]

g_gch = guaranteed(1)
g_k2 = guaranteed(2)
print('Cardinals aleph_n (n=0..8) where lam^{<lam}=lam (universal model guaranteed for ALL countable T):')
print('  GCH           :', g_gch)
print('  2^aleph_j=aleph_{j+2}:', g_k2)
assert g_gch == N
assert g_k2 == [0]
print('=> the set of cardinals where universality is automatic differs across ZFC-consistent')
print('   universes (all of them vs. only aleph_0). The spec fixes no set-theoretic hypotheses,')
print('   so the truth of "a theory with minimum spectrum exists" is not even well-posed.')

# ---------------------------------------------------------------
# Part 2: 'minimum' depends on the unstated ordering of spectra.
# ---------------------------------------------------------------
spectra = {
    'T1': frozenset({1, 2, 3, 4, 5}),
    'T2': frozenset({2, 3, 4, 5}),
    'T3': frozenset({1, 3, 5}),
}

def minimum(order_le):
    names = list(spectra)
    return [a for a in names if all(order_le(spectra[a], spectra[b]) for b in names)]

by_inclusion = minimum(lambda x, y: x <= y)
by_size = minimum(lambda x, y: len(x) <= len(y))
print('Toy spectra family:', {k: sorted(v) for k, v in spectra.items()})
print('Minimum under set inclusion  :', by_inclusion)
print('Minimum under cardinality    :', by_size)
assert by_inclusion == [] and by_size == ['T3']
print('=> existence of a "minimum" flips with the choice of order; the spec names none')
print('   (inclusion, Shelah-style embeddability/club-guessing orders, tail-equivalence mod finite, etc.),')
print('   nor the class of theories (countable? complete? vocabulary size?) nor the embedding notion')
print('   (elementary embedding vs. plain embedding).')

# ---------------------------------------------------------------
# Part 3: verifier mismatch.
# ---------------------------------------------------------------
print('Verifier adapter is exact_numeric_verifier, but the question quantifies over all')
print('first-order theories and all cardinals; no finite numeric certificate can witness or')
print('refute it. Acceptance reduces to a Lean/Coq proof of an undefined statement.')
