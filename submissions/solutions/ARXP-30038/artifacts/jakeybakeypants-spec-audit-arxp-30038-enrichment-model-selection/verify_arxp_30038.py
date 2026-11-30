from fractions import Fraction as F


def characterize(model, K):
    # x' = x(1-x/K) - p(x)y; y' = (p(x)-d)y.
    x, d = F(1), F(1, 2)
    if model == 'linear':
        p, dp = x / 2, F(1, 2)
    elif model == 'saturating':
        p, dp = x / (1 + x), 1 / (1 + x) ** 2
    else:
        raise ValueError(model)
    y = x * (1 - x / K) / p
    assert x > 0 and y > 0
    assert x * (1 - x / K) - p * y == 0 and (p - d) * y == 0
    a, b = 1 - 2 * x / K - dp * y, -p
    c, e = dp * y, p - d
    trace, det = a + e, a * e - b * c
    assert det > 0 and trace != 0
    verdict = 'locally asymptotically stable' if trace < 0 else 'unstable'
    print(f'{model:10} K={K}: equilibrium=({x}, {y}), trace={trace}, determinant={det}, {verdict}')
    return x, y, trace, det


def main():
    results = {(model, K): characterize(model, K)
               for model in ('linear', 'saturating') for K in (2, 4)}
    assert results[('linear', 2)] == (F(1), F(1), F(-1, 2), F(1, 4))
    assert results[('linear', 4)] == (F(1), F(3, 2), F(-1, 4), F(3, 8))
    assert results[('saturating', 2)] == (F(1), F(1), F(-1, 4), F(1, 8))
    assert results[('saturating', 4)] == (F(1), F(3, 2), F(1, 8), F(3, 16))
    print('Same enrichment (K=2 to K=4), same coexistence equilibria: the linear model stays locally stable; the saturating model loses local stability.')
    print('All quantities are exact rationals. This demonstrates ambiguity in the written specification, not acceptance by a deployed verifier.')


if __name__ == '__main__':
    main()
