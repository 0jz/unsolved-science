import math
import random

# CS-10029 audit: the statement 'Is the Steiner ratio of the Euclidean plane equal to 2/sqrt(3)?'
# never fixes the ratio's direction (SMT/MST vs MST/SMT), and its 'exact_numeric_verifier'
# criteria can be satisfied by one trivial 3-point instance.
# Pure stdlib, no numpy/scipy.

S3 = math.sqrt(3.0)

def d(p, q):
    return math.hypot(p[0] - q[0], p[1] - q[1])

def tri_mst_smt(A, B, C):
    a, b, c = d(B, C), d(A, C), d(A, B)
    s = sorted([a, b, c])
    mst = s[0] + s[1]
    area = abs((B[0]-A[0])*(C[1]-A[1]) - (C[0]-A[0])*(B[1]-A[1])) / 2.0
    # largest angle < 120 deg  <=>  longest^2 < sum of other two^2 + product of them
    if s[2]**2 < s[0]**2 + s[1]**2 + s[0]*s[1]:
        smt = math.sqrt((a*a + b*b + c*c) / 2.0 + 2.0 * S3 * area)
    else:
        smt = mst
    return mst, smt

TARGET = 2.0 / S3        # value quoted in the spec  (~1.1547)
RECIP = S3 / 2.0         # reciprocal convention     (~0.8660)

print('Spec constant 2/sqrt(3) =', TARGET, '; reciprocal sqrt(3)/2 =', RECIP)

# 1. Equilateral triangle, side 1
A, B, C = (0.0, 0.0), (1.0, 0.0), (0.5, S3 / 2)
mst, smt = tri_mst_smt(A, B, C)
print('\n[1] Equilateral triangle: MST=%.12f SMT=%.12f' % (mst, smt))
print('    MST/SMT = %.12f  (== 2/sqrt3 ? %s)' % (mst / smt, abs(mst / smt - TARGET) < 1e-12))
print('    SMT/MST = %.12f  (== 2/sqrt3 ? %s)' % (smt / mst, abs(smt / mst - TARGET) < 1e-12))
# exact: (MST/SMT)^2 = 4/3 -> numeric 'exact' check passes in one convention only
print('    (MST/SMT)^2 = %.12f vs 4/3 = %.12f' % ((mst / smt) ** 2, 4.0 / 3.0))

# 2. Same data, same literal question, opposite answers depending on convention
conv_a = abs(mst / smt - TARGET) < 1e-12   # ratio := MST/SMT (sup), as in the spec's source
conv_b = abs(smt / mst - TARGET) < 1e-12   # ratio := SMT/MST (inf), the original Gilbert-Pollak form
print('\n[2] Convention A (sup MST/SMT) gives 2/sqrt3 =', conv_a)
print('    Convention B (inf SMT/MST) gives 2/sqrt3 =', conv_b, '(the conjectured value there is sqrt3/2)')
assert conv_a and not conv_b

# 3. A 3-point-only 'verifier' saturates the claimed value, so numeric agreement is vacuous
random.seed(10029)
best = 0.0
for _ in range(20000):
    P = [(random.random(), random.random()) for _ in range(3)]
    m, s = tri_mst_smt(*P)
    if s > 1e-9:
        best = max(best, m / s)
print('\n[3] Max MST/SMT over 20000 random triangles = %.6f (<= %.6f)' % (best, TARGET))
assert best <= TARGET + 1e-9
print('    The equilateral triangle already attains 2/sqrt3 exactly (n=3, finite, zero approximation),')
print('    which meets the stated criteria literally but only shows the trivial lower bound sup >= 2/sqrt3.')

# 4. Unit square: shows a finite exact instance strictly below the bound
mst_sq = 3.0
smt_sq = 1.0 + S3
print('\n[4] Unit square: MST/SMT = %.6f < %.6f; SMT/MST = %.6f > %.6f' %
      (mst_sq / smt_sq, TARGET, smt_sq / mst_sq, RECIP))
assert mst_sq / smt_sq < TARGET

print('\nCONCLUSION: the spec fixes neither the ratio direction nor the quantifier over all finite point sets in R^2.')
print('A finite exact_numeric_verifier cannot certify a universal sup/inf claim; only a formal proof can.')
