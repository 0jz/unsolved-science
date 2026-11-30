from collections import Counter


def cycle(k):
    # Vertices encode words of length k-1, including leading zeros.
    vertices = 10**(k-1)
    next_digit = [0] * vertices
    path = [(0, None)]
    reversed_digits = []
    while path:
        node, incoming = path[-1]
        if next_digit[node] < 10:
            digit = next_digit[node]
            next_digit[node] += 1
            path.append(((10*node + digit) % vertices, digit))
        else:
            path.pop()
            if incoming is not None:
                reversed_digits.append(str(incoming))
    return "".join(reversed(reversed_digits))


for k in range(1, 5):
    period = cycle(k)
    assert len(period) == 10**k
    cyclic = period + period[:k]
    for j in range(1, k+1):
        counts = Counter(cyclic[i:i+j] for i in range(len(period)))
        assert len(counts) == 10**j and set(counts.values()) == {10**(k-j)}
    longer = {cyclic[i:i+k+1] for i in range(len(period))}
    assert len(longer) == 10**k < 10**(k+1)
    print(f"K={k}, period {len(period)}, missing length-{k+1} words: {10**(k+1)-len(longer)}")
