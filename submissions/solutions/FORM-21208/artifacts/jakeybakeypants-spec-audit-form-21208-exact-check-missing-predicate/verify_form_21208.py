from itertools import product


def gram_error(matrix):
    n = len(matrix)
    return max(
        abs(sum(a * b for a, b in zip(x, y, strict=True)) - n * (i == j))
        for i, x in enumerate(matrix)
        for j, y in enumerate(matrix)
    )


def exact_hadamard(matrix):
    n = len(matrix)
    return n > 0 and all(
        len(row) == n and all(type(x) is int and x in (-1, 1) for x in row)
        for row in matrix
    ) and gram_error(matrix) == 0


def circulant(first_row):
    n = len(first_row)
    return tuple(tuple(first_row[(j - i) % n] for j in range(n)) for i in range(n))


def main():
    control = circulant((-1, 1, 1, 1))
    n = 8
    witness = tuple(
        tuple((-1) ** ((i & j).bit_count() % 2) for j in range(n))
        for i in range(n)
    )
    errors = [gram_error(circulant(row)) for row in product((-1, 1), repeat=n)]
    assert exact_hadamard(control)
    assert exact_hadamard(witness)
    assert len(errors) == 256 and min(errors) == 4 and errors.count(0) == 0
    print('Order 4 control: one certificate passes both exact predicates.')
    print(f'Order {n} unrestricted: exact witness accepted, Gram error = {gram_error(witness)}.')
    print(f'Order {n} circulant: {errors.count(0)} of {len(errors)} first rows pass; best Gram error = {min(errors)}.')
    print('Zero approximation does not determine which mathematical claim is certified.')


if __name__ == '__main__':
    main()
