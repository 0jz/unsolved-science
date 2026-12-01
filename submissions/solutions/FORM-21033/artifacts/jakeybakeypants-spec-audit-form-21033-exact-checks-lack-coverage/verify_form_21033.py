from math import factorial, prod


def matrix(t, roots):
    lower_right = 0 if roots is None else prod(t - r for r in roots)
    return ((1, 0), (0, lower_right))


def det(m):
    return m[0][0] * m[1][1] - m[0][1] * m[1][0]


def transcript(roots, points):
    return tuple((t, matrix(t, roots), det(matrix(t, roots))) for t in points)


def main():
    points = tuple(range(1, 33))
    baseline = transcript(None, points)
    alternative = transcript(points, points)
    assert baseline == alternative
    assert all(value == 0 for _, _, value in alternative)
    witness = 0
    assert witness not in points
    good = det(matrix(witness, None))
    bad = det(matrix(witness, points))
    assert good == 0 and bad == factorial(32)
    print(f'Exact transcripts agree on all {len(points)} inputs, including every matrix entry.')
    print(f'At unchecked input t={witness}: baseline determinant={good}, alternative determinant={bad}.')
    print('The baseline is singular for every integer input; the alternative is not.')
    print('This demonstrates a gap in exact finite checking without a coverage proof, not a test of a deployed adapter.')


if __name__ == '__main__':
    main()
