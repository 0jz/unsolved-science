def make_square(order, high_digits):
    return [
        [
            order * high_digits[(row + 2 * column + 1) % order]
            + (2 * row + column + 1) % order
            + 1
            for column in range(order)
        ]
        for row in range(order)
    ]


def magic_signature(square):
    order = len(square)
    entries = sorted(value for row in square for value in row)
    line_sums = tuple(sum(row) for row in square)
    line_sums += tuple(sum(column) for column in zip(*square))
    line_sums += (
        sum(square[i][i] for i in range(order)),
        sum(square[i][order - 1 - i] for i in range(order)),
    )
    return entries, line_sums


def opposite_pair_errors(square):
    entries = [value for row in square for value in row]
    target = len(entries) + 1
    return [
        abs(entries[i] + entries[-1 - i] - target)
        for i in range(len(entries) // 2)
    ]


def main():
    order = 5
    regular = make_square(order, (0, 1, 2, 3, 4))
    irregular = make_square(order, (1, 0, 2, 3, 4))
    entries, line_sums = magic_signature(regular)
    assert magic_signature(irregular) == (entries, line_sums)
    assert entries == list(range(1, 26))
    assert line_sums == (65,) * 12
    assert regular[2][2] == irregular[2][2] == 13
    regular_errors = opposite_pair_errors(regular)
    irregular_errors = opposite_pair_errors(irregular)
    assert regular_errors == [0] * 12
    assert sorted(irregular_errors) == [0] * 2 + [5] * 10
    print(f'Both squares contain 1 through 25 exactly once, have center 13, and have {len(line_sums)} line sums of {line_sums[0]}.')
    for label, errors in (('Regular', regular_errors), ('Irregular', irregular_errors)):
        failures = sum(error != 0 for error in errors)
        print(f'{label}: {failures}/{len(errors)} opposite pairs fail the required sum of 26. Maximum absolute error: {max(errors)}.')


if __name__ == '__main__':
    main()
