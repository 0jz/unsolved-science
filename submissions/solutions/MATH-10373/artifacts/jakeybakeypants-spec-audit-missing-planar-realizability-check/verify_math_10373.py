from fractions import Fraction as F
from itertools import combinations

# Corner order: (0,0), (1,0), (0,1), (1,1).
corners = ((0, 0), (1, 0), (0, 1), (1, 1))
a, b, c, d = radii = tuple(F(n, 11) for n in (8, 13, 4, 11))
assert len(set(radii)) == 4 and min(radii) > 0
opposite_residual = a*a + d*d - b*b - c*c
assert opposite_residual == 0
print(f'Opposite-corner squared-sum residual: {opposite_residual}')
for i, j in combinations(range(4), 2):
    length_sq = sum((p-q)**2 for p, q in zip(corners[i], corners[j]))
    lower_margin = length_sq - (radii[i]-radii[j])**2
    upper_margin = (radii[i]+radii[j])**2 - length_sq
    assert lower_margin > 0 and upper_margin > 0
    print(f'Pair {i}-{j}: exact triangle margins {lower_margin}, {upper_margin}')

x = (1 + a*a - b*b) / 2
y = (1 + a*a - c*c) / 2
assert 0 < x < 1 and 0 < y < 1
residuals = tuple(r*r - ((x-u)**2 + (y-v)**2)
                  for r, (u, v) in zip(radii, corners))
assert residuals == (F(2159, 58564),) * 4
print(f'Unique planar candidate: ({x}, {y})')
print(f'Claimed minus planar squared distances: {residuals}')
print('All four radii are realized at height sqrt(2159/58564), but not in the plane.')
