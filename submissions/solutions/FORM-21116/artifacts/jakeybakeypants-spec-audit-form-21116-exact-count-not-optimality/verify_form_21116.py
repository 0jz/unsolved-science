from itertools import combinations


def instance(k):
    left = range(k)
    right = range(k, 2 * k)
    edges = [(u, v, 0) for group in (left, right)
             for u, v in combinations(group, 2)]
    edges.extend((u, u + k, 1) for u in left)
    a, b = 2 * k, 2 * k + 1
    edges.extend([(0, a, 0), (0, b, 0), (a, b, 1)])
    return 2 * k + 2, edges


def disagreement(edges, mask):
    return sum((((mask >> u) ^ (mask >> v)) & 1) != negative
               for u, v, negative in edges)


def main():
    print('Signed-graph line index of balance: exact witness check versus exact optimum')
    for k in (3, 5, 7):
        n, edges = instance(k)
        candidate = 0
        claimed_index = k + 1
        cost = disagreement(edges, candidate)
        min_flip_delta = min(disagreement(edges, candidate ^ (1 << u)) - cost
                             for u in range(n))
        exact_witness_check = cost == claimed_index and min_flip_delta >= 0
        # Complementing all vertex labels preserves each edge disagreement.
        exact_index = min(disagreement(edges, mask)
                          for mask in range(0, 1 << n, 2))
        optimum_witness = sum(1 << u for u in range(k, 2 * k))
        assert disagreement(edges, optimum_witness) == exact_index == 1
        assert exact_witness_check and claimed_index > exact_index
        print(f'n={n}: claimed index={claimed_index}, exact witness cost={cost}, '
              f'min flip delta={min_flip_delta}, witness check={exact_witness_check}, '
              f'exact index={exact_index}, overstatement factor={claimed_index // exact_index}x')
    print('Exact evaluation of a feasible labeling, even with local optimality, does not certify the minimum.')


if __name__ == '__main__':
    main()
