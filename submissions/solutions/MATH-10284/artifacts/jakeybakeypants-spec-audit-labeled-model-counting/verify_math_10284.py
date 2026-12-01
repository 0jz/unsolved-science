def in_predicate(n, mask):
    pair, parity = divmod(n, 2)
    return parity == ((mask >> pair) & 1)


def main():
    width = 12
    signatures = set()
    for mask in range(1 << width):
        signature = 0
        for i in range(width):
            even = in_predicate(2 * i, mask)
            odd = in_predicate(2 * i + 1, mask)
            assert even != odd
            signature |= int(odd) << i
        assert signature == mask
        signatures.add(signature)
    assert len(signatures) == 1 << width
    print(f'{len(signatures)} distinct labeled models witnessed by their first {2 * width} predicate values.')
    print('Every interpretation selects exactly one member of each pair on N, so the predicate and its complement are both infinite.')
    print('Bijections on the two parts give an isomorphism to the reference structure with the even numbers as its predicate. Its complete theory forces both parts to be infinite, so there is exactly one countable isomorphism type.')
    print('Allowing an arbitrary infinite bit sequence gives an injection from {0,1}^N: at the first differing bit i, the models disagree on 2*i. A unary predicate on N has at most 2^aleph_0 interpretations, so the labeled count is exactly 2^aleph_0.')


if __name__ == '__main__':
    main()
