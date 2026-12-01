from itertools import combinations

TOP = (-1, 0)


def leq(x, y):
    return x == y or y == TOP or (x != TOP and x[0] < y[0])


def stage(n, flat):
    points = [(0, 0), TOP]
    if flat:
        t = n * (n + 1) // 2
        points.extend((1, j) for j in range(n))
        points.extend((r, 0) for r in range(2, t + 2))
    else:
        for k in range(1, n + 1):
            points.extend((2 * k - 1, j) for j in range(k))
            points.append((2 * k, 0))
    return points


def exact_width(points):
    # Include equality in each incomparability neighborhood.
    # If these neighborhoods partition the poset, each is an antichain
    # and every pair from different neighborhoods is comparable.
    assert len(points) == len(set(points))
    groups = {
        x: frozenset(y for y in points if x == y or not (leq(x, y) or leq(y, x)))
        for x in points
    }
    assert all(groups[y] == group for group in set(groups.values()) for y in group)
    return max(map(len, groups.values()))


for n in range(1, 25):
    good, bad = stage(n, False), stage(n, True)
    good_score = (len(good), exact_width(good))
    bad_score = (len(bad), exact_width(bad))
    assert good_score == bad_score == (2 + n + n * (n + 1) // 2, n)
    print(f'Stage {n:2}: exact (size, width) agrees: {good_score}')

# In the flat limit, j ranges over all nonnegative integers at rank 1.
# In the other limit, only rank 2*k-1 is nonsingleton, with exactly k points.
witness = [(1, j) for j in range(128)]
assert all(not leq(x, y) and not leq(y, x) for x, y in combinations(witness, 2))
print('Flat limit: checked all 8128 pairs in a 128-point prefix of the infinite antichain.')
print('Other limit: any antichain lies in one rank; rank 2*k-1 has exactly k points.')
print('The profile formulas agree for every n, but only the flat limit has an infinite antichain.')
