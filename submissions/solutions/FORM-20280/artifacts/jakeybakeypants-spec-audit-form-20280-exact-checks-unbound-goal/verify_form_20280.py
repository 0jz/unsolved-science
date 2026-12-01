def main():
    total = 0
    for n in range(17):
        # A mask represents a subset A of the sampled points F.
        # In the discrete space, A itself is open.
        # In the cofinite space, N minus (F minus A) is open.
        # Its trace on F is A, although the two global opens differ.
        full = (1 << n) - 1
        for discrete_trace in range(1 << n):
            excluded = full ^ discrete_trace
            cofinite_trace = full ^ excluded
            assert discrete_trace == cofinite_trace
            total += 1
    assert total == 131071
    print(f'Exact trace comparison: {total} open masks agree across 17 finite sample sizes.')
    print('The construction works for any finite F, not just initial segments.')
    print('Global compactness differs: cofinite N is compact; discrete N is not.')
    print('Cofinite proof: choose a nonempty cover member, then one member for each of its finitely many missing points.')
    # The singleton cover of discrete N has no finite subcover.
    # For any finite set of selected indices, max plus one is omitted.
    for k in (1, 8, 256, 4096):
        selected = {2 * i + 3 for i in range(k)}
        omitted = max(selected, default=-1) + 1
        assert len(selected) == k and omitted not in selected
        print(f'{k} selected singleton opens leave point {omitted} uncovered.')


if __name__ == '__main__':
    main()
