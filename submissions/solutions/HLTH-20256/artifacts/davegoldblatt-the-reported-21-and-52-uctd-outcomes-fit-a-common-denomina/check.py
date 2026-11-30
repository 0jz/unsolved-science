"""Reconstruct a shared patient denominator from the two reported percentages."""

def possible_counts(size, percent, rounded):
    if rounded:
        return [x for x in range(size + 1)
                if (2 * percent - 1) * size <= 200 * x < (2 * percent + 1) * size]
    return [x for x in range(size + 1)
            if percent * size <= 100 * x < (percent + 1) * size]


def compatible(rounded):
    results = []
    for size in range(1, 42):
        for evolved in possible_counts(size, 21, rounded):
            for continued in possible_counts(size, 52, rounded):
                if evolved + continued <= size:
                    results.append((size, evolved, continued, size - evolved - continued))
    return results


assert compatible(True) == [(29, 6, 15, 8), (33, 7, 17, 9)]
assert [row[0] for row in compatible(False)] == [19, 23, 38]
assert [(e, e + 41 - n) for n, e, _, _ in compatible(True)] == [(6, 18), (7, 15)]
assert (100 * 9) // 41 == 21
print(compatible(True))
