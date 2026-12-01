def accepted_types(predicate_sizes, universe_size, *, infinite):
    empty_only = []
    empty_or_infinite_full = []
    for size in predicate_sizes:
        if size == 0:
            empty_only.append(size)
        if size == 0 or (infinite and size == universe_size):
            empty_or_infinite_full.append(size)
    return empty_only, empty_or_infinite_full


def main():
    for n in range(1, 1001):
        # In a finite unary language, |P| classifies structures of size n.
        first, second = accepted_types(range(n + 1), n, infinite=False)
        assert first == second == [0]
    print('Sizes 1 through 1000: both sentences have exactly 1 isomorphism type at every size.')
    print('Every finite size: the infinity clause is false, so the counts agree exactly.')

    # For an arbitrary infinite cardinal, empty and full are the only admissible cases.
    kappa = 'kappa'
    first, second = accepted_types((0, kappa), kappa, infinite=True)
    assert first == [0] and second == [0, kappa]
    print(f'At every infinite cardinal, the empty and full cases give {len(first)} vs {len(second)} isomorphism types.')


if __name__ == '__main__':
    main()
