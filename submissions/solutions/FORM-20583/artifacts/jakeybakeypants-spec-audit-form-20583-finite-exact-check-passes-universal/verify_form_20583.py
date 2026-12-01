import sys


def has_square_suffix(w):
    n = len(w)
    for half in range(1, n // 2 + 1):
        if w[n - half:] == w[n - 2 * half:n - half]:
            return True
    return False


def squarefree_words(max_len, alphabet='abc'):
    levels = {0: ['']}
    for n in range(1, max_len + 1):
        nxt = []
        for w in levels[n - 1]:
            for ch in alphabet:
                v = w + ch
                if not has_square_suffix(v):
                    nxt.append(v)
        levels[n] = nxt
    return levels


def right_extendable(w, alphabet='abc'):
    return any(not has_square_suffix(w + ch) for ch in alphabet)


def main():
    max_len = 12
    levels = squarefree_words(max_len)
    print('FORM-20583 audit: finite exact check vs universal claim')
    print('Toy combinatorics-on-words claim C: every squarefree ternary word is right-extendable by one letter')
    first_fail = None
    for n in range(1, max_len + 1):
        words = levels[n]
        dead = [w for w in words if not right_extendable(w)]
        status = 'PASS' if not dead else 'FAIL'
        print('length %2d: squarefree=%5d dead_ends=%4d exact_check=%s' % (n, len(words), len(dead), status))
        if dead and first_fail is None:
            first_fail = (n, dead[0])
    assert first_fail is not None
    n0, w0 = first_fail
    print('Smallest counterexample length:', n0, 'word:', w0)
    for ch in 'abc':
        print('  extend by', ch, '->', w0 + ch, 'square suffix:', has_square_suffix(w0 + ch))
    # A verifier of the form 'exact numeric verification with zero approximation'
    # that accepts a bounded exhaustive certificate accepts C for every bound < n0.
    for bound in range(1, n0):
        ok = all(right_extendable(w) for n in range(1, bound + 1) for w in levels[n])
        assert ok
    print('Exact exhaustive certificates for bounds 1 to %d all PASS with zero approximation,' % (n0 - 1))
    print('yet the universal claim C is FALSE (counterexample at length %d).' % n0)
    print('Conclusion: tier1_formal/exact_numeric_verifier does not distinguish a bounded finite check from a formal proof; no target statement or bound semantics are specified.')
    assert n0 == 7 and w0 == 'abacaba'
    return 0


if __name__ == '__main__':
    sys.exit(main())
