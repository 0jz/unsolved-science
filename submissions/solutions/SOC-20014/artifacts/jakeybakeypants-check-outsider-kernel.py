"""Check SOC-20014 witnesses and payoff certificates using exact fractions."""

from fractions import Fraction as F
from itertools import combinations, product
from math import prod


def replace(report, player, value):
    return report[:player] + (value,) + report[player + 1:]


def stage(payoff, kernel, player, state, action):
    return sum(
        weight * payoff(player, state[player], action, y)
        for y, weight in enumerate(kernel[state])
    )


def interim(stage_at, marginals, player, true_type, report_type):
    supports = [tuple(p) for p in marginals]
    supports[player] = (true_type,)
    return sum(
        prod(marginals[j][state[j]] for j in range(len(state)) if j != player)
        * stage_at(state, replace(state, player, report_type))
        for state in product(*supports)
    )


def optimal_rules(profiles, actions, kernel, payoff):
    for state in profiles:
        totals = {
            action: sum(
                stage(payoff, kernel, i, state, action) for i in range(len(state))
            )
            for action in actions
        }
        yield state, [action for action in actions if totals[action] == max(totals.values())]


def check_dependent_kernel(marginals, kernel):
    profiles = tuple(kernel)
    for state, neighbor in combinations(profiles, 2):
        differences = [i for i in range(len(state)) if state[i] != neighbor[i]]
        if len(differences) == 1 and kernel[state] != kernel[neighbor]:
            i = differences[0]
            break
    else:
        raise AssertionError("Nonconstant kernel must have a varying edge")

    j = next(k for k in range(len(state)) if k != i)
    event = next(y for y in range(len(kernel[state])) if kernel[state][y] != kernel[neighbor][y])
    if kernel[state][event] < kernel[neighbor][event]:
        state, neighbor = neighbor, state
    a, b = state[i], neighbor[i]
    low, high = kernel[neighbor][event], kernel[state][event]
    forbidden = {kernel[replace(state, i, s)][event] for s in marginals[i]}
    cutoff = (low + high) / 2
    while cutoff in forbidden:
        cutoff = (cutoff + high) / 2
    delta = min(cutoff - low, high - cutoff) / 2
    supports = [tuple(p) for p in marginals]
    supports[i] = (0, 1)
    actions = tuple(product(*supports))

    def payoff(k, own_type, action, outsider):
        x = action[i]
        if k == i:
            return x * {a: -delta, b: delta}.get(own_type, 0)
        marker = -4 * (action[k] != own_type)
        if k != j:
            return marker
        matches_context = all(action[l] == state[l] for l in range(len(state)) if l != i)
        incentive = (outsider == event) - cutoff if matches_context else -2
        return marker + x * incentive

    rule = {}
    for t, maximizers in optimal_rules(profiles, actions, kernel, payoff):
        assert len(maximizers) == 1
        rule[t] = maximizers[0]
        assert all(rule[t][k] == t[k] for k in range(len(t)) if k != i)
    assert rule[state][i] == 1 and rule[neighbor][i] == 0

    def payoff_from_report(t, report):
        return stage(payoff, kernel, i, t, rule[report])

    gain_a = interim(payoff_from_report, marginals, i, a, b) - interim(
        payoff_from_report, marginals, i, a, a
    )
    gain_b = interim(payoff_from_report, marginals, i, b, a) - interim(
        payoff_from_report, marginals, i, b, b
    )
    expected_gain = delta * prod(
        marginals[k][state[k]] for k in range(len(state)) if k != i
    )
    assert gain_a == gain_b == expected_gain > 0
    return gain_a + gain_b


def check_constant_kernel(marginals, kernel):
    profiles = tuple(kernel)
    players = range(len(marginals))
    actions = tuple(product((0, 1), repeat=len(marginals)))

    def payoff(i, own, action, y):
        return ((i + 2) * (own + 1) + 4 * action[i] + (3 + y) * sum(action)) % 11 - 5

    rule = {state: opts[0] for state, opts in optimal_rules(profiles, actions, kernel, payoff)}
    compensation = {}
    for i in players:
        def others_payoff(t, report):
            return sum(stage(payoff, kernel, j, t, rule[report]) for j in players if j != i)

        for s in marginals[i]:
            compensation[i, s] = interim(others_payoff, marginals, i, s, s)

    def transfer(i, report):
        charge = sum(compensation[j, report[j]] for j in players if j != i)
        return compensation[i, report[i]] - charge / (len(marginals) - 1)

    for report in profiles:
        assert sum(transfer(i, report) for i in players) == 0
    for i in players:
        def net_payoff(t, report):
            return stage(payoff, kernel, i, t, rule[report]) + transfer(i, report)

        for t, s in product(marginals[i], repeat=2):
            assert interim(net_payoff, marginals, i, t, t) >= interim(
                net_payoff, marginals, i, t, s
            )


def check_parity():
    prior = {
        (a, b, c): F(3 if c == a ^ b else 1, 16)
        for a, b, c in product((0, 1), repeat=3)
    }
    assert sum(prior.values()) == 1 and min(prior.values()) > 0
    for i, j in combinations(range(3), 2):
        for a, b in product((0, 1), repeat=2):
            assert sum(p for t, p in prior.items() if t[i] == a and t[j] == b) == F(1, 4)
    def outsider_payoff(true_type, action):
        return int(true_type == action)

    for c in (0, 1):
        assert outsider_payoff(c, c) > outsider_payoff(c, 1 - c)

    profiles = tuple(product((0, 1), repeat=2))
    marginals = ({0: F(1, 2), 1: F(1, 2)},) * 2

    def payoff(i, t, p_one, outsider):
        if i == 0:
            return -p_one if t[0] == 1 else p_one - 1
        return 3 * (p_one if t[1] ^ outsider else 1 - p_one)

    def worth(rule):
        return sum(
            p * sum(payoff(i, (a, b), rule[a, b], c) for i in (0, 1))
            for (a, b, c), p in prior.items()
        )

    def raw_interim(i, rule, t, s):
        return sum(
            2 * p * payoff(i, state[:2], rule[replace(state[:2], i, s)], state[2])
            for state, p in prior.items()
            if state[i] == t
        )

    def cycle_gap(rule):
        return sum(raw_interim(0, rule, t, 1 - t) - raw_interim(0, rule, t, t) for t in (0, 1))

    efficient = {t: t[0] for t in profiles}
    for t in profiles:
        conditional = []
        for x in (0, 1):
            conditional.append(sum(
                4 * prior[t + (c,)] * sum(payoff(i, t, x, c) for i in (0, 1))
                for c in (0, 1)
            ))
        assert conditional[t[0]] == F(5, 4) > conditional[1 - t[0]] == F(3, 4)
    assert worth(efficient) == F(5, 4)
    assert cycle_gap(efficient) == 2

    # The coefficients of expected transfers in the two-report sum vanish.
    for key in profiles:
        def basis_transfer(_, report):
            return F(report == key)

        transfer_gain = sum(
            interim(basis_transfer, marginals, 0, t, 1 - t)
            - interim(basis_transfer, marginals, 0, t, t)
            for t in (0, 1)
        )
        assert transfer_gain == 0

    # Both sides are affine in the four lottery probabilities, so equality
    # on all vertices proves it throughout the lottery hypercube.
    for choices in product((0, 1), repeat=len(profiles)):
        rule = dict(zip(profiles, choices))
        assert cycle_gap(rule) == 8 * (worth(rule) - 1)

    constant = dict.fromkeys(profiles, 0)
    assert worth(constant) == 1
    for i, t in product((0, 1), repeat=2):
        assert raw_interim(i, constant, t, t) == raw_interim(i, constant, t, 1 - t)
    print("Parity prior: full support and all three pairs independent")
    print("Parity example: unrestricted worth 5/4, deviation-cycle gap 2")
    print("Parity example: optimal BIC worth 1, exact welfare loss 1/4")


def main():
    if not __debug__:
        raise SystemExit("Run without -O so certificate assertions are enabled.")

    distributions = (
        {0: F(1, 3), 1: F(2, 3)},
        {0: F(2, 5), 1: F(3, 5)},
        {0: F(4, 7), 1: F(3, 7)},
    )
    positive_count = negative_count = 0
    min_gap = None
    for n in (2, 3):
        marginals = distributions[:n]
        profiles = tuple(product(*marginals))
        for probabilities in product((F(1, 4), F(3, 4)), repeat=len(profiles)):
            kernel = dict(zip(profiles, ((p, 1 - p) for p in probabilities)))
            if len(set(probabilities)) == 1:
                check_constant_kernel(marginals, kernel)
                positive_count += 1
            else:
                gap = check_dependent_kernel(marginals, kernel)
                min_gap = gap if min_gap is None else min(min_gap, gap)
                negative_count += 1
    print(f"Constant kernels: balanced BIC transfers checked on {positive_count} instances")
    print(f"Nonconstant kernels: {negative_count} exact witnesses, minimum cycle gap {min_gap}")

    # An extra type has the midpoint probability, so the witness must choose
    # a different cutoff. The third coalition member has a single type.
    marginals = ({0: F(1, 3), 1: F(1, 3), 2: F(1, 3)}, distributions[1], {0: F(1)})
    kernel = {}
    for state in product(*marginals):
        p = (F(3, 4), F(1, 4), F(1, 2))[state[0]]
        kernel[state] = (p, (1 - p) * F(2, 3), (1 - p) * F(1, 3))
    gap = check_dependent_kernel(marginals, kernel)
    assert gap == F(1, 20)
    print(f"Three-type, three-outcome kernel: exact witness with cycle gap {gap}")

    check_parity()


if __name__ == "__main__":
    main()
