from itertools import product


def main():
    # Finite model of the distinction between a baseline and a submitted axiom.
    baseline = [(a, b) for a, b in product((False, True), repeat=2)]
    goal = lambda a, b: not a or b
    print(f'Baseline models: {len(baseline)}')
    for label, claim, expected_count in (
        ('positive', goal, 3),
        ('negative', lambda a, b: not goal(a, b), 1),
    ):
        extension = [(a, b) for a, b in baseline if claim(a, b)]
        countermodels = [(a, b) for a, b in baseline if not claim(a, b)]
        assert len(extension) == expected_count
        assert len(countermodels) == 4 - expected_count
        print(f'{label}: {len(extension)} models after assuming the conclusion, {len(countermodels)} countermodels under the baseline')

    print('\nLean 4 source illustrating the direct axiom dependency:')
    print('axiom submitterAxiom : (2 : Nat) > 3')
    print('theorem claimed : (2 : Nat) > 3 := submitterAxiom')
    print('#print axioms claimed')
    assert 2 <= 3
    print('Exact arithmetic confirms the displayed theorem statement is false over the natural numbers.')


if __name__ == '__main__':
    main()
