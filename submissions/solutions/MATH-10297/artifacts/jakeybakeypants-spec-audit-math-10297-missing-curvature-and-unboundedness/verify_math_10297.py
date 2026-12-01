def unit_shift(values):
    t, rem = divmod(values[1] - values[0] - 1, 2)
    return rem == 0 and all(q == (t + i) ** 2 for i, q in enumerate(values))


def second_differences(values):
    return [c - 2 * b + a for a, b, c in zip(values, values[1:], values[2:])]


def exact_length_four(root_cap):
    squares = sorted(r * r for r in range(root_cap + 1))
    square_set = set(squares)
    checked = 0
    failures = []
    for a in squares:
        for b in squares:
            c = 2 * b - a + 2
            d = 2 * c - b + 2
            if c in square_set and d in square_set:
                values = (a, b, c, d)
                checked += 1
                if not unit_shift(values):
                    failures.append(values)
    return checked, failures


for n in (4, 100, 10000):
    values = [(2 * i + 1) ** 2 for i in range(n)]
    diffs = set(second_differences(values))
    assert diffs == {8} and not unit_shift(values)
    print(f'Length {n}: constant second difference 8, not a unit shift')
print('The same formula works for every length at least 3: its quadratic coefficient is 4.')

witness = tuple(r * r for r in (6, 23, 32, 39))
assert second_differences(witness) == [2, 2] and not unit_shift(witness)
_, failures = exact_length_four(39)
assert witness in failures
first_bad_square = min(max(values) for values in failures)
first_bad_cap = next(r for r in range(40) if r * r == first_bad_square)
cap = first_bad_cap - 1
checked, failures = exact_length_four(cap)
assert checked > 0 and not failures
_, failures = exact_length_four(first_bad_cap)
assert failures
example = failures[0]
print(f'Exact bounded check at root cap {cap}: {checked} eligible sequences, zero counterexamples')
print(f'At root cap {first_bad_cap}: {len(failures)} counterexamples; first sequence {example}')
print(f'Explicit unbounded length-four counterexample: {witness}, differences {second_differences(witness)}')
