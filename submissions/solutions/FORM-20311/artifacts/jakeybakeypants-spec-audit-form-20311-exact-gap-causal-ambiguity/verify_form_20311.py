from fractions import Fraction


def observed(world):
    return tuple((assigned, y1 if assigned else y0) for assigned, y0, y1 in world)


def mean(values):
    values = tuple(values)
    return Fraction(sum(values), len(values))


def observed_gap(rows):
    return mean(score for assigned, score in rows if assigned) - mean(score for assigned, score in rows if not assigned)


def ate(world):
    return mean(y1 - y0 for _, y0, y1 in world)


def extreme_completion(rows, maximize):
    return tuple(
        (assigned, (0 if maximize else 100) if assigned else score,
         score if assigned else (100 if maximize else 0))
        for assigned, score in rows
    )


def main():
    benefit = ((1, 50, 70), (1, 60, 80), (0, 50, 70), (0, 60, 80))
    harm = ((1, 90, 70), (1, 100, 80), (0, 50, 30), (0, 60, 40))
    rows = observed(benefit)
    assert rows == observed(harm)
    assert all(0 <= score <= 100 for world in (benefit, harm) for _, y0, y1 in world for score in (y0, y1))
    gap = observed_gap(rows)
    positive, negative = ate(benefit), ate(harm)
    assert gap == positive == 20 and negative == -20
    lower = extreme_completion(rows, False)
    upper = extreme_completion(rows, True)
    assert observed(lower) == rows == observed(upper)
    assert (ate(lower), ate(upper)) == (-40, 60)
    print(f'Identical assignment and observed score rows: {rows}')
    print(f'Exact observed mean gap: {gap} points in both worlds')
    print(f'True cohort average effects: {positive} and {negative} points')
    print(f'Sharp effect bounds with only the 0 to 100 score restriction: [{ate(lower)}, {ate(upper)}] points')


if __name__ == '__main__':
    main()
