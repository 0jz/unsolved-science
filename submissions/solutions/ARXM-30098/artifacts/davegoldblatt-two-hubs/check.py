"""Check all labelled simple graphs on four through seven vertices with integer arithmetic."""
from collections import Counter
from itertools import combinations
from math import comb, isqrt


def radical_sum(edge_types):
    coefficients = Counter()
    for x, y in edge_types:
        radicand = x * x + x * y + y * y
        factor = 1
        i = 2
        while i * i <= radicand:
            while radicand % (i * i) == 0:
                radicand //= i * i
                factor *= i
            i += 1
        coefficients[radicand] += factor
    return coefficients


def strict_less(a, b):
    # A strict inequality between these enclosing rational endpoints certifies the sign.
    scale = 10**6
    upper = sum(c * (isqrt(r * scale**2) + 1) for r, c in a.items())
    lower = sum(c * isqrt(r * scale**2) for r, c in b.items())
    return upper < lower


def profile(n, j):
    x, y = n-j, j
    return radical_sum([(x, y)] + [(x, 1)] * (x-1) + [(y, 1)] * (y-1))


def classified_graphs(n):
    edges = list(combinations(range(n), 2))
    incidence = [sum(1 << i for i, edge in enumerate(edges) if v in edge) for v in range(n)]
    for mask in range(1 << len(edges)):
        degrees = [(mask & row).bit_count() for row in incidence]
        if degrees.count(1) != n-2 or 0 in degrees:
            continue
        present = [edge for i, edge in enumerate(edges) if mask & (1 << i)]
        neighbors = [set() for _ in range(n)]
        for x, y in present:
            neighbors[x].add(y)
            neighbors[y].add(x)
        reached, pending = {0}, [0]
        while pending:
            fresh = neighbors[pending.pop()] - reached
            reached.update(fresh)
            pending.extend(fresh)
        if len(reached) == n:
            hubs = sorted(d for d in degrees if d != 1)
            yield hubs, radical_sum((degrees[x], degrees[y]) for x, y in present)


def main():
    for n in range(4, 129):
        previous = profile(n, 1)
        for j in range(2, n//2 + 1):
            current = profile(n, j)
            assert strict_less(current, previous)
            previous = current
    print("All consecutive profile comparisons certified for n=4 through 128.")
    for n in range(4, 8):
        low, high, star = profile(n, n//2), profile(n, 2), profile(n, 1)
        assert strict_less(high, star)
        seen = Counter()
        for (j, other), score in classified_graphs(n):
            assert other == n-j and score == profile(n, j)
            assert (score == low) if j == n//2 else strict_less(low, score)
            assert (score == high) if j == 2 else strict_less(score, high)
            seen[j] += 1
        assert set(seen) == set(range(2, n//2 + 1))
        assert sum(seen.values()) == comb(n, 2) * (2**(n-2) - 2)
        print(f"n={n}: {sum(seen.values())} eligible labelled graphs, degree splits {dict(sorted(seen.items()))}")


if __name__ == "__main__":
    main()
