"""Compare the closed cylinder endpoints to direct recursive deletion with Fractions."""
from fractions import Fraction as F
from itertools import product


def check(gap, reserve, masses, depth):
    intervals = {(): (F(0), F(1))}
    gaps_removed = F(0)
    for n in range(1, depth + 1):
        width = gap(n)
        assert reserve(n-1) == width + 2 * reserve(n)
        children = {}
        for parent, (left, right) in intervals.items():
            lword, rword = parent + (0,), parent + (1,)
            assert masses(parent) == masses(lword) + masses(rword)
            a = left + reserve(n) + masses(lword)
            b = right - reserve(n) - masses(rword)
            assert left < a < b < right and b-a == width
            children[lword] = (left, a)
            children[rword] = (b, right)
        gaps_removed += 2 ** (n-1) * width
        assert sum(r-l for l, r in children.values()) == 1-gaps_removed
        for word in product((0, 1), repeat=n):
            start = sum(reserve(j) + masses(word[:j-1] + (0,)) + gap(j)
                        for j in range(1, n+1) if word[j-1])
            assert children[word] == (start, start + reserve(n) + masses(word))
        intervals = children
    return intervals


def main():
    # Weighted deletions telescope: 2^(n-1) * gap(n) = scale/(n(n+1)).
    for scale in (F(1), F(1, 2)):
        def gap(n):
            return scale / (2 ** (n-1) * n * (n+1))

        def reserve(n):
            return scale / (2 ** n * (n+1))

        def equal(word):
            return (1-scale) / 2 ** len(word)

        def biased(word):
            return (1-scale) * F(3, 4) ** word.count(0) * F(1, 4) ** word.count(1)

        def atomic(word):
            return (1-scale) if 1 not in word else F(0)

        for masses in (equal, biased, atomic):
            leaves = check(gap, reserve, masses, 7)
            if masses is atomic:
                assert leaves[(0,) * 7] == (0, reserve(7) + 1-scale)
            if masses is equal:
                for word, (l, r) in leaves.items():
                    reflected = tuple(1-i for i in word)
                    assert leaves[reflected] == (1-r, 1-l)
    print("Closed endpoints, deleted lengths and mass identities agree through seven levels.")


if __name__ == "__main__":
    main()
