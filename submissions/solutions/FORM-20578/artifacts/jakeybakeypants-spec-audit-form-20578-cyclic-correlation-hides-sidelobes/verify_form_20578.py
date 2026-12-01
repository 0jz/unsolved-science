def periodic(x):
    n = len(x)
    return tuple(sum(x[i] * x[(i + k) % n] for i in range(n)) for k in range(1, n))


def aperiodic(x):
    n = len(x)
    return tuple(sum(x[i] * x[i + k] for i in range(n - k)) for k in range(1, n))


def peak(values):
    return max(map(abs, values))


def main():
    x = (1, 1, 1, -1, -1, 1, -1)
    y = x[1:] + x[:1]
    bound = 1
    assert periodic(x) == periodic(y) == (-1,) * 6
    assert aperiodic(x) == (0, -1, 0, -1, 0, -1)
    assert aperiodic(y) == (-2, -1, 0, -1, 0, 1)
    assert peak(periodic(y)) <= bound < peak(aperiodic(y))
    assert peak(aperiodic(x)) <= bound
    print(f'Illustrative acceptance bound: peak absolute nonzero-lag autocorrelation <= {bound}')
    for name, seq in [('original', x), ('one-step rotation', y)]:
        for metric, values in [('periodic', periodic(seq)), ('aperiodic', aperiodic(seq))]:
            score = peak(values)
            print(f'{name}, {metric}: sidelobes={values}, peak={score}, passes={score <= bound}')
    print('The entire exact periodic sidelobe vector is unchanged, but the aperiodic verdict flips.')


if __name__ == '__main__':
    main()
