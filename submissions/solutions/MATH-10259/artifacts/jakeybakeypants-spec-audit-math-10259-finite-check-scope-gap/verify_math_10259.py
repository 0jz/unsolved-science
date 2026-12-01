from collections import Counter
from itertools import combinations, permutations
from math import comb


def alternates(word, a, b):
    last = -1
    for x in word:
        if x == a or x == b:
            if x == last:
                return False
            last = x
    return True


def prism_words(k):
    # Cyclic shifts preserve alternation in uniform words. Rotate to
    # start in the first triangle and relabel the matched pairs so its
    # projection is 012 repeated. The other triangle has six orders.
    left = (0, 1, 2) * k
    for order in permutations((3, 4, 5)):
        right = order * k
        for tail in combinations(range(1, 6 * k), 3 * k - 1):
            word = [-1] * (6 * k)
            for i, x in zip((0,) + tail, left):
                word[i] = x
            j = 0
            for i in range(6 * k):
                if word[i] == -1:
                    word[i] = right[j]
                    j += 1
            yield word


def has_prism_cross_edges(word):
    return all(alternates(word, a, b) == (b == a + 3)
               for a in range(3) for b in range(3, 6))


def add_leaf(word, leaf):
    # Put one new letter before the first 0 and two around the second 0.
    # The new letter alternates with 0 only: its last two copies have
    # no other vertex between them.
    out = []
    hits = 0
    for x in word:
        if x == 0:
            hits += 1
            if hits <= 2:
                out.append(leaf)
        out.append(x)
        if x == 0 and hits == 2:
            out.append(leaf)
    return out


def check_representation(word, n, edges):
    assert Counter(word) == {v: 3 for v in range(n)}
    actual = {(a, b) for a, b in combinations(range(n), 2)
              if alternates(word, a, b)}
    assert actual == edges


def main():
    tested = 0
    hits = 0
    for word in prism_words(2):
        tested += 1
        hits += has_prism_cross_edges(word)
    assert tested == 6 * comb(11, 5) and hits == 0
    word = next(w for w in prism_words(3) if has_prism_cross_edges(w))
    edges = set(combinations(range(3), 2)) | set(combinations(range(3, 6), 2))
    edges.update((v, v + 3) for v in range(3))
    check_representation(word, 6, edges)
    print(f'Prism: {hits} hits in {tested} normalized 2-uniform candidates')
    print('Prism 3-uniform witness:', *word)
    cutoff = 12
    checked = 0
    false_negatives = 0
    for n in range(6, 25):
        if n > 6:
            word = add_leaf(word, n - 1)
            edges.add((0, n - 1))
        check_representation(word, n, edges)
        # Restricting any 2-uniform witness to the six base vertices
        # would represent the prism, which the exhaustive test ruled out.
        # No member is complete, so 1-uniform representation is excluded.
        certified_exact_three = True
        truncated_claim = certified_exact_three and n <= cutoff
        if n <= cutoff:
            assert truncated_claim == certified_exact_three
            checked += 1
        else:
            assert not truncated_claim
            false_negatives += 1
            if n == cutoff + 1:
                print(f'First missed connected graph: n={n}, edges={len(edges)}, exact representation number=3')
    print(f'Cutoff {cutoff}: {checked} exact agreements on this family inside the cutoff; {false_negatives} certified false negatives above it')
    print('For any finite cutoff at least 6, the same leaf extension gives a counterexample at cutoff + 1.')


if __name__ == '__main__':
    main()
