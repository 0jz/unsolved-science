def key(n, first_proof):
    if first_proof is not None and n >= first_proof:
        return -n - 1
    return n


def main():
    count = 100_000
    assert all(key(n + 1, None) - key(n, None) == 1 for n in range(count))
    print(f'No contradiction proof: {count:,} consecutive key differences equal +1.')
    for first_proof in (0, 17, 1_000_000):
        assert all(
            key(n + 1, first_proof) - key(n, first_proof) == -1
            for n in range(first_proof, first_proof + count)
        )
        print(f'First contradiction proof at code {first_proof:,}: {count:,} consecutive key differences equal -1.')
    print('For every natural n, the no-proof branch has key(n) = n, so it has order type omega.')
    print('For every k >= 0, a first proof at s gives key(s+k) = -s-k-1, hence an infinite descending chain.')
    print('With the switch defined by bounded ZFC proof search, these identities give a ZFC proof that well-foundedness is equivalent to Con(ZFC).')
    print('Assuming consistency, the second incompleteness theorem distinguishes two presentations of the same order type: ordinary < is provably well-founded and the switched order is not.')
    print('The finite checks illustrate the identities in both branches. The unprovability conclusion uses the second incompleteness theorem.')


if __name__ == '__main__':
    main()
