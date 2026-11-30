from itertools import combinations, product


def histogram_3sum(values):
    bound = max(map(abs, values), default=0)
    counts = [0] * (2 * bound + 1)
    for value in values:
        counts[value + bound] += 1
    occupied = [index - bound for index, count in enumerate(counts) if count]
    pair_checks = 0
    for i, a in enumerate(occupied):
        for j in range(i, len(occupied)):
            b = occupied[j]
            pair_checks += 1
            if a == b and counts[a + bound] < 2:
                continue
            c = -a - b
            if abs(c) <= bound and counts[c + bound] >= 1 + (c == a) + (c == b):
                return True, pair_checks
    return False, pair_checks


def main():
    cases = 0
    for size in range(7):
        for values in product(range(-2, 3), repeat=size):
            expected = any(a + b + c == 0 for a, b, c in combinations(values, 3))
            actual, _ = histogram_3sum(values)
            assert actual == expected, values
            cases += 1
    print(f'Exact agreement with distinct-index brute force on {cases:,} arrays.')

    for n in (128, 256, 512):
        fixed = ([-3, 1, 5] * ((n + 2) // 3))[:n]
        growing = [4 * (i - n // 2) + 1 for i in range(n)]
        assert all(value % 4 == 1 for value in fixed + growing)
        fixed_answer, fixed_pairs = histogram_3sum(fixed)
        growing_answer, growing_pairs = histogram_3sum(growing)
        assert not fixed_answer and not growing_answer
        assert fixed_pairs == 6 and growing_pairs == n * (n + 1) // 2
        print(f'n={n:3d}  fixed pair checks={fixed_pairs:6,d}  growing pair checks={growing_pairs:7,d}')


if __name__ == '__main__':
    main()
