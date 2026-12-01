from fractions import Fraction as F
from itertools import product


def distribution(model, drug, clamp=None):
    table = {(marker, outcome): F(0) for marker, outcome in product(range(2), repeat=2)}
    for u, v in product(range(2), repeat=2):
        mass = (F(1, 4) if u else F(3, 4)) * (F(1, 8) if v else F(7, 8))
        natural_marker = drug ^ u
        marker = natural_marker if clamp is None else clamp
        outcome = (marker if model == 'mediator' else drug ^ u) ^ v
        table[marker, outcome] += mass
    assert sum(table.values()) == 1
    return table


def response(table):
    return sum(p for (marker, outcome), p in table.items() if outcome == 1)


def drug_contrast(model, clamp=None):
    return response(distribution(model, 1, clamp)) - response(distribution(model, 0, clamp))


def main():
    a, b = 'mediator', 'noncausal marker'
    max_gap = F(0)
    for drug in range(2):
        left, right = distribution(a, drug), distribution(b, drug)
        assert all(p > 0 for p in left.values())
        max_gap = max(max_gap, max(abs(left[key] - right[key]) for key in left))
        print(f'Drug={drug}: shared P(marker, outcome) in order 00, 01, 10, 11: ' + ', '.join(map(str, left.values())))
    assert max_gap == 0
    print(f'Maximum joint probability gap across both randomized arms: {max_gap}')
    for model, expected_clamp in [(a, F(0)), (b, F(3, 8))]:
        natural = drug_contrast(model)
        clamped = drug_contrast(model, clamp=0)
        marker_effect = response(distribution(model, 0, clamp=1)) - response(distribution(model, 0, clamp=0))
        assert natural == F(3, 8) and clamped == expected_clamp
        assert marker_effect == (F(3, 4) if model == a else F(0))
        print(f'{model}: randomized drug effect={natural}; drug effect with marker fixed at 0={clamped}; effect of setting marker from 0 to 1 at drug=0={marker_effect}')


if __name__ == '__main__':
    main()
