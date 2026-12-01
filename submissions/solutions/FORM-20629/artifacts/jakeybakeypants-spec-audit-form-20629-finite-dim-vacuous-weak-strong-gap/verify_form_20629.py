from fractions import Fraction
import math

# FORM-20629: strong convergence of subgradients of convex functions along directions.
# The catalog entry gives no concrete statement, only a template, and asks for
# 'exact algebraic/numeric verification with zero approximation'.
# The property is only non-trivial in infinite dimensions, where weak and strong
# convergence differ. In R^M they coincide, so any finite exact check is vacuous.
#
# Explicit example on l2: f(x) = sup_n ( x_n - 1/n^2 ).
#   f is convex and 1-Lipschitz, since it is a sup of 1-Lipschitz affine maps.
#   f >= 0 = f(0) because x_n -> 0, so 0 is in the subdifferential at 0.
# Direction d_n = 1/n, which lies in l2.
# At x = t*d with t = 1/k, the term t/n - 1/n^2 is uniquely maximised at n = 2k,
# so the subgradient is e_{2k}.

def argmax_inf(k):
    t = Fraction(1, k)
    best_n, best_v, ties = None, None, 0
    for n in range(1, 4 * k + 11):
        v = t / n - Fraction(1, n * n)
        if best_v is None or v > best_v:
            best_n, best_v, ties = n, v, 1
        elif v == best_v:
            ties += 1
    return best_n, ties

print('--- Infinite-dimensional f on l2, exact rational arithmetic ---')
idx = []
for k in [1, 5, 50, 500, 2000]:
    n, ties = argmax_inf(k)
    assert n == 2 * k and ties == 1
    idx.append(n)
    print('t=1/%d: unique active index n=%d, subgradient e_%d, norm=1, <e_n,y>=1/n=%.6f for y=(1/n)'
          % (k, n, n, 1.0 / n))
for a, b in zip(idx, idx[1:]):
    print('||e_%d - e_%d|| = %.6f (sqrt2=%.6f)' % (a, b, math.sqrt(2), math.sqrt(2)))
print('Subgradients along d have norm 1 and stay sqrt(2) apart (not Cauchy),')
print('so there is NO strong limit. They tend weakly to 0, with ||0|| != 1.')

print('--- Finite truncations R^M: an exact check passes ---')
for M in [10, 100, 1000]:
    seen = set()
    for k in range(M // 2 + 1, M // 2 + 6):
        t = Fraction(1, k)
        vals = [(t / n - Fraction(1, n * n), n) for n in range(1, M + 1)]
        seen.add(max(vals)[1])
    assert seen == {M}
    print('M=%d: for all small t the subgradient is exactly e_%d (constant). '
          'Exact error 0: strong convergence verified.' % (M, M))
print('Every finite truncation yields exact strong convergence, but the limit e_M')
print('has norm 1 and moves with M. The true l2 behaviour (weak-only, limit 0)')
print('is invisible to any finite exact numeric verifier.')
print('RESULT: exact_numeric_verifier cannot distinguish weak from strong convergence; spec is vacuous.')
