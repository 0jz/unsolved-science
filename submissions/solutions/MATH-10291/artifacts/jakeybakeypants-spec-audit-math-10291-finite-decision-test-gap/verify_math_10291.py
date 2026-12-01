def sentence(depth, negate=False):
    core = 'exists X. forall x. (X(x) iff x < x)'
    formula = 'forall z. ' * depth + core
    return f'not ({formula})' if negate else formula


def main():
    # The empty set is Borel. Vacuous universal quantifiers preserve truth
    # because the real order is nonempty.
    tests = {
        sentence(depth, negate): not negate
        for depth in range(2048)
        for negate in (False, True)
    }
    witness = sentence(2048)
    assert witness not in tests

    def submitted_algorithm(formula):
        return tests.get(formula, False)

    def modified_algorithm(formula):
        return formula == witness or submitted_algorithm(formula)

    submitted_matches = sum(submitted_algorithm(f) == t for f, t in tests.items())
    modified_matches = sum(modified_algorithm(f) == t for f, t in tests.items())
    assert submitted_matches == modified_matches == len(tests)
    assert submitted_algorithm(witness) is False
    assert modified_algorithm(witness) is True
    print(f'Exact benchmark matches: {submitted_matches}/{len(tests)} and {modified_matches}/{len(tests)}')
    print(f'Held-out true BMTO sentence: 2048 vacuous universal quantifiers, {len(witness)} characters')
    print('Required answer: True. Submitted answer: False. Modified answer: True.')


if __name__ == '__main__':
    main()
