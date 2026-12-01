from itertools import combinations


def measure(n, edges):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    degree = [len(neighbors) for neighbors in adj]
    sigma = sum((degree[u] - degree[v]) ** 2 for u, v in edges)
    seen = {0}
    stack = [0]
    while stack:
        for v in adj[stack.pop()]:
            if v not in seen:
                seen.add(v)
                stack.append(v)
    return sigma, len(seen) == n


def main():
    n, m = 6, 10
    possible_edges = list(combinations(range(n), 2))
    all_values = set()
    connected_values = set()
    count = connected_count = 0
    zero_witness = None
    for edges in combinations(possible_edges, m):
        value, connected = measure(n, edges)
        count += 1
        all_values.add(value)
        if connected:
            connected_count += 1
            connected_values.add(value)
        if value == 0 and zero_witness is None:
            zero_witness = edges
    assert count == 3003 and connected_count > 0
    assert min(all_values) == 0 and min(connected_values) > 0
    assert measure(n, zero_witness) == (0, False)
    print(f'Exhaustive integer check: n={n}, m={m}, graphs={count}, connected={connected_count}')
    print(f'All simple graphs: minimum sigma={min(all_values)}, zero attainable={0 in all_values}')
    print(f'Connected simple graphs: minimum sigma={min(connected_values)}, zero attainable={0 in connected_values}')
    print(f'Exact minimum gap: {min(connected_values) - min(all_values)}')
    print(f'Zero witness edges: {zero_witness}')


if __name__ == '__main__':
    main()
