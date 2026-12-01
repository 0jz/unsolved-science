from fractions import Fraction
from math import comb

# Each batch records adult counts for morphs X and Y, followed by
# marker A reads and total reads from a pooled adult assay.
BATCHES = [(3, 3, 20, 40), (7, 7, 30, 60), (11, 11, 40, 80)]


def observation_law(adult_of_a):
    result = []
    for nx, ny, _, depth in BATCHES:
        count_a = nx if adult_of_a == 'X' else ny
        p = Fraction(count_a, nx + ny)
        result.append(tuple(comb(depth, k) * p**k * (1 - p)**(depth - k)
                            for k in range(depth + 1)))
    return tuple(result)


law_x = observation_law('X')
law_y = observation_law('Y')
assert law_x == law_y
likelihood_ratio = Fraction(1)
for (_, _, reads_a, _), px, py in zip(BATCHES, law_x, law_y):
    likelihood_ratio *= px[reads_a] / py[reads_a]
assert likelihood_ratio == 1
forced_claim = 'X'
accuracy = tuple(int(forced_claim == truth) for truth in ('X', 'Y'))
assert accuracy == (1, 0)
print('Adults scored:', sum(nx + ny for nx, ny, _, _ in BATCHES))
print('Pooled marker reads:', sum(depth for _, _, _, depth in BATCHES))
print('All batch read-count distributions identical:', law_x == law_y)
print('Exact likelihood ratio, X versus Y:', likelihood_ratio)
print('Correctness of claiming X in the two worlds:', accuracy)
print('Best possible forced-choice accuracy under equal prior odds: 50%')
