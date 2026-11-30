"""Exact coefficient, cubic and Hessian checks using only the standard library."""

from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import comb
from random import Random


def model(n, h, k):
    return sum(comb(2*h, j) * 3**j * comb(n-3*h, k-j)
               for j in range(min(k, 2*h)+1) if k-j <= n-3*h)


def check_factors():
    for length in range(3, 14, 2):
        j = length//2
        counts = [0]*(j+1)
        full = (1 << length)-1
        for mask in range(1 << length):
            shifted = ((mask << 1) & full) | (mask >> (length-1))
            if not (shifted & mask):
                counts[mask.bit_count()] += 1
        for k, count in enumerate(counts):
            bound = comb(j-1, k) + (3*comb(j-1,k-1) if k else 0)
            assert count >= bound
    entries = 0
    for n in range(1, 61):
        d = n//3
        for k in range(n+1):
            values = [model(n,h,k) for h in range(d+1)]
            expected = comb(n,k) if k <= n-d else 0
            assert min(values) == expected
            if 0 < k <= n-d:
                assert all(x > expected for x in values[1:])
            entries += len(values)
    return entries


def haf(matrix, k, allowed=None):
    n = len(matrix)
    @lru_cache(None)
    def count(mask, needed):
        if needed == 0:
            return 1
        if mask.bit_count() < 2*needed:
            return 0
        bit = mask & -mask
        i = bit.bit_length()-1
        remaining = mask ^ bit
        value = count(remaining, needed)
        for j in range(i+1, n):
            if matrix[i][j] and remaining >> j & 1:
                value += matrix[i][j]*count(remaining ^ (1 << j), needed-1)
        return value
    return count((1 << n)-1 if allowed is None else allowed, k)


def stochastic(n, seed):
    rng = Random(seed)
    vertices = list(range(n))
    matrix = [[0]*n for _ in vertices]
    for weight in range(1, 6):
        rng.shuffle(vertices)
        for a,b in zip(vertices[::2],vertices[1::2]):
            matrix[a][b] += weight
            matrix[b][a] += weight
    return [[F(v,15) for v in row] for row in matrix]


def add(B, A, scale):
    return [[b+scale*a for b,a in zip(br,ar)] for br,ar in zip(B,A)]


def cubic_check(B):
    n = len(B)
    u = F(1,n-1)
    U = [[0 if i==j else u for j in range(n)] for i in range(n)]
    A = add(B,U,-1)
    entries = [A[i][j] for i,j in combinations(range(n),2)]
    E = sum(x*x for x in entries)
    trace = 6*sum(A[i][j]*A[j][k]*A[k][i] for i,j,k in combinations(range(n),3))
    predicted = u*comb(n-4,2)*E/2 + (4*sum(x**3 for x in entries)-trace)/6
    actual = haf(B,3)-15*comb(n,6)*u**3
    assert predicted == actual
    if n==8:
        assert actual >= E/63
    elif n>=10:
        assert actual >= 7*E/18


def size_s_matchings(B, mask, s):
    if s == 0:
        yield F(1), mask
        return
    if mask.bit_count() < 2*s:
        return
    # An increasing edge list avoids multiplicity. Keep endpoints not used by L separately.
    edges = [(i,j,B[i][j]) for i,j in combinations(range(len(B)),2) if B[i][j]]
    for matching in combinations(edges, s):
        removed = 0
        weight = F(1)
        for i,j,w in matching:
            ends = (1 << i) | (1 << j)
            if removed & ends:
                break
            removed |= ends
            weight *= w
        else:
            yield weight, mask ^ removed


def second_derivative(B, A, k):
    # The central differences at steps 1 and 2 cancel the quartic term exactly.
    assert k <= 4
    base = haf(B,k)
    central = [haf(add(B,A,t),k)+haf(add(B,A,-t),k)-2*base for t in (1,2)]
    return (16*central[0]-central[1])/12


def hessian_check(B, A, k):
    n = len(B)
    full = (1 << n)-1
    exact = 2*sum(weight*haf(A,2,remaining)
                  for weight, remaining in size_s_matchings(B,full,k-2))
    assert second_derivative(B,A,k) == exact
    s = k-2
    D = F(n,2)-2*s+2
    E = sum(A[i][j]**2 for i,j in combinations(range(n),2))
    if D > 0:
        assert exact >= haf(B,s)*E*(1-2*s*(2*s+1)/D)


def check_weighted():
    for n in (6,8,10,12):
        for seed in range(3):
            B = stochastic(n, seed)
            cubic_check(B)
        A = add(stochastic(n,300),stochastic(n,301),-1)
        for k in range(2,min(4,n//2)+1):
            hessian_check(B,A,k)
    split = [[0 if i==j else F(1,3) if i//3==j//3 else F(1,9)
              for j in range(6)] for i in range(6)]
    cubic_check(split)
    assert haf(split,3) == F(29,243)
    assert F(3,25)-haf(split,3) == F(4,6075)


if __name__ == '__main__':
    count = check_factors()
    check_weighted()
    print(f'{count} exact factor coefficients; cycle enumeration, cubic gaps and Hessians passed.')
