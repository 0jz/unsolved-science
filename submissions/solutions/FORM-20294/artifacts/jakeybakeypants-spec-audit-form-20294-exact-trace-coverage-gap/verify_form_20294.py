from itertools import product

ADD, REMOVE, CHECKOUT = range(3)
ADDED, REMOVED, EMPTY, PAID, ERROR = range(5)
ACTIONS = (ADD, REMOVE, CHECKOUT)
WITNESS = (ADD, REMOVE, ADD, CHECKOUT)


def run(workflow, faulty=False):
    cart = 0
    responses = []
    edges = set()
    for i, action in enumerate(workflow):
        before = cart
        if action == ADD:
            cart, response = 1, ADDED
        elif action == REMOVE:
            cart, response = 0, REMOVED
        else:
            response = PAID if cart else EMPTY
            cart = 0
            if faulty and i >= 3 and workflow[i - 3:i + 1] == WITNESS:
                response = ERROR
        responses.append(response)
        edges.add((before, action, cart))
    return (tuple(responses), cart), edges


def audit(depth):
    total = 0
    mismatches = []
    covered = set()
    for length in range(1, depth + 1):
        for workflow in product(ACTIONS, repeat=length):
            expected, edges = run(workflow)
            actual, _ = run(workflow, faulty=True)
            covered.update(edges)
            total += 1
            if actual != expected:
                mismatches.append(workflow)
    return total, mismatches, covered


def main():
    total3, bad3, covered3 = audit(3)
    total4, bad4, covered4 = audit(4)
    expected_edges = {
        (state, action, int(action == ADD))
        for state in (0, 1) for action in ACTIONS
    }
    assert covered3 == covered4 == expected_edges
    assert total3 == 39 and not bad3
    assert total4 == 120 and bad4 == [WITNESS]
    expected, _ = run(WITNESS)
    actual, _ = run(WITNESS, faulty=True)
    assert expected == ((ADDED, REMOVED, ADDED, PAID), 0)
    assert actual == ((ADDED, REMOVED, ADDED, ERROR), 0)
    print(f'Depth 3: {total3 - len(bad3)}/{total3} exact matches; {len(covered3)}/6 nominal state-action edges covered')
    print(f'Depth 4: {total4 - len(bad4)}/{total4} exact matches; {len(covered4)}/6 nominal state-action edges covered')
    print('Unique failing workflow: add, remove, add, checkout')
    print(f'Expected checkout PAID ({expected[0][-1]}), observed ERROR ({actual[0][-1]}); final cart is empty in both')


if __name__ == '__main__':
    main()
