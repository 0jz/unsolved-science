#!/usr/bin/env python3
"""Exact, standard-library checks for the SOC-20093 bundle procurement proof."""

from fractions import Fraction as Q
from itertools import combinations, permutations, product


def demand(prices, coalition):
    return sum(price for i, price in enumerate(prices) if coalition & (1 << i))


def choose(worth, prices, order):
    return next(s for s in order if demand(prices, s) <= worth[s])


def price_bounds(worth, n):
    lower = tuple(worth[1 << i] for i in range(n))
    upper = tuple(worth[-1] - sum(lower) + floor for floor in lower)
    return lower, upper


def threshold_payoffs(worth, prices, order):
    lower, upper = price_bounds(worth, len(prices))
    result = []
    for i, price in enumerate(prices):
        residuals = []
        for s in order:
            if s & (1 << i):
                residuals.append(worth[s] - demand(prices, s) + price)
            elif demand(prices, s) <= worth[s]:
                break
        residual = max(residuals, default=lower[i] - 1)
        result.append(min(upper[i], residual) if residual >= lower[i] else 0)
    return tuple(result)


def deviation_oracle(worth, prices, order):
    """Evaluate the actual buyer response at every feasible-price breakpoint.

    Inside any open interval between breakpoints, the payoff is zero or equal
    to the posted price. At the right endpoint, only coalitions containing the
    deviator can lose feasibility immediately afterward. If the seller was
    selected inside the interval, the winning coalition is still feasible at
    the endpoint, which preserves selection and attains the interval supremum.
    """
    lower, upper = price_bounds(worth, len(prices))
    result = []
    for i, price in enumerate(prices):
        cutoffs = {lower[i], upper[i]}
        for s in range(len(worth)):
            if s & (1 << i):
                residual = worth[s] - demand(prices, s) + price
                if lower[i] <= residual <= upper[i]:
                    cutoffs.add(residual)
        best = 0
        for t in cutoffs:
            changed = prices[:i] + (t,) + prices[i + 1 :]
            if choose(worth, changed, order) & (1 << i):
                best = max(best, t)
        result.append(best)
    return tuple(result)


def order_by_volume(volumes):
    return sorted(
        range(1 << len(volumes)),
        key=lambda s: (demand(volumes, s), s),
        reverse=True,
    )


def solve_square(rows):
    matrix = [list(map(Q, row)) for row in rows]
    n = len(matrix)
    for col in range(n):
        pivot = next((r for r in range(col, n) if matrix[r][col]), None)
        if pivot is None:
            return None
        matrix[col], matrix[pivot] = matrix[pivot], matrix[col]
        divisor = matrix[col][col]
        matrix[col] = [value / divisor for value in matrix[col]]
        for r in range(n):
            if r != col:
                factor = matrix[r][col]
                matrix[r] = [a - factor * b for a, b in zip(matrix[r], matrix[col])]
    return tuple(row[-1] for row in matrix)


def dot(coefficients, activities):
    return sum(a * b for a, b in zip(coefficients, activities))


def production_worth(resources, coalition):
    technology = ((1, 0, 1), (1, 1, 0), (0, 2, 0), (0, 0, 2))
    rows = [coeffs + (amount if coalition & (1 << i) else 0,)
            for i, (coeffs, amount) in enumerate(zip(technology, resources))]
    rows.extend(((-1, 0, 0, 0), (0, -1, 0, 0), (0, 0, -1, 0)))
    feasible_vertices = []
    for active in combinations(rows, 3):
        vertex = solve_square(active)
        if vertex is not None and all(dot(row[:3], vertex) <= row[3] for row in rows):
            feasible_vertices.append(vertex)
    return max(dot((3, 4, 4), vertex) for vertex in feasible_vertices)


def verify_witness():
    resources = (1, 1, 2, 2)
    worth = tuple(production_worth(resources, s) for s in range(16))
    expected = (0, 0, 0, 3, 0, 0, 4, 4, 0, 4, 0, 4, 0, 4, 4, 8)
    assert worth == expected, worth
    order = order_by_volume(resources)
    prices = tuple(map(Q, (1, 1, 3, 3)))
    assert choose(worth, prices, order) == 15
    assert sum(prices) == worth[-1] == 8
    assert tuple(s for s in range(16) if demand(prices, s) < worth[s]) == (3,)
    assert threshold_payoffs(worth, prices, order) == deviation_oracle(worth, prices, order) == prices

    favor_first = order_by_volume((5, 1, 1, 1))
    changed = (Q(2),) + prices[1:]
    assert choose(worth, changed, favor_first) == 3
    assert threshold_payoffs(worth, prices, favor_first)[0] == Q(2)

    profile_count = 0
    for candidate in product(range(9), repeat=4):
        if sum(candidate) == 8:
            profile_count += 1
            assert threshold_payoffs(worth, candidate, order) == deviation_oracle(worth, candidate, order)
    print("Four-seller LP values by coalition bitmask:", tuple(map(int, worth)))
    print("Full sale pays (1, 1, 3, 3); best unilateral payoffs are (1, 1, 3, 3).")
    print("Coalition {1,2}: worth 3, paid 2. Prioritize seller 1: deviation price 2 sells.")
    print(f"Threshold and direct oracle agree on {profile_count} integer full-budget profiles of the witness.")


def verify_shared_resources():
    endowments = ((1, 0), (0, 1), (2, 1), (1, 2))
    first, second = tuple(zip(*endowments))
    pooled = tuple((demand(first, s), demand(second, s)) for s in range(16))
    worth = tuple(min(bundle) for bundle in pooled)
    prices = (Q(1, 4), Q(1, 4), Q(7, 4), Q(7, 4))
    assert sum(prices) == worth[-1] == 4
    assert tuple(s for s in range(16) if demand(prices, s) <= worth[s]) == (0, 3, 6, 9, 15)
    assert tuple(s for s in range(16) if demand(prices, s) < worth[s]) == (3,)
    assert all(a > b for s in (6, 9) for a, b in zip(pooled[s], pooled[3]))
    assert not (6 & 1) and not (9 & 2)
    for weight_a, weight_b in ((1, 1), (1, 100), (100, 1)):
        volume = tuple(weight_a * a + weight_b * b for a, b in endowments)
        order = order_by_volume(volume)
        assert choose(worth, prices, order) == 15
        assert threshold_payoffs(worth, prices, order) == deviation_oracle(worth, prices, order) == prices
    print("Shared-resource witness pays (1/4, 1/4, 7/4, 7/4).")
    print("Only coalition {1,2} is underpriced: worth 1, paid 1/2.")
    print("Both exclusion alternatives strictly dominate {1,2} in both resource coordinates.")


def verify_partial_sale():
    # Sellers 2 and 3 offer substitute quantities of the second resource.
    endowments = ((1, 0), (0, 2), (0, 1))
    first, second = zip(*endowments)
    worth = tuple(min(demand(first, s), demand(second, s)) for s in range(8))
    assert worth == (0, 0, 0, 1, 0, 1, 0, 1)
    # Each order extends componentwise resource dominance, including equality
    # ties resolved by a fixed priority. Check all strict extensions directly.
    resources = tuple((demand(first, s), demand(second, s)) for s in range(8))
    valid_orders = 0
    for descending in permutations(range(1, 7)):
        order = (7,) + descending + (0,)
        rank = {s: j for j, s in enumerate(order)}
        if any(rank[s] >= rank[t] for s in order for t in order
               if resources[s] != resources[t] and
               all(x >= y for x, y in zip(resources[s], resources[t]))):
            continue
        valid_orders += 1
        for alpha in (Q(0), Q(1,4), Q(1,2), Q(3,4), Q(1)):
            prices = (alpha, 1-alpha, Q(1))
            actual = (alpha, 1-alpha, Q(0))
            assert choose(worth, prices, order) == 3
            assert threshold_payoffs(worth, prices, order) == actual
            assert deviation_oracle(worth, prices, order) == actual
            assert sum(actual) == worth[7] == 1
            assert worth[5] - demand(actual, 5) == 1-alpha
    assert valid_orders == 14
    print(f"Three-seller efficient partial sale: 5 profiles on all {valid_orders} "
          "resource-monotone orders pass; at price (0,1,1), coalition {1,3} "
          "loses the entire grand worth.")


def verify_three_seller_instances():
    orders = []
    for inner in permutations(range(1, 7)):
        order = (7,) + inner + (0,)
        ranks = {s: index for index, s in enumerate(order)}
        if all(ranks[s] < ranks[t] for s in order for t in order if s != t and s & t == t):
            orders.append(order)

    games = 0
    checked = 0
    equilibria = 0
    for total in range(4):
        for a, b, c in product(range(2), repeat=3):
            if a + b + c > total:
                continue
            pair_ranges = (range(a + b, total - c + 1), range(a + c, total - b + 1),
                           range(b + c, total - a + 1))
            for ab, ac, bc in product(*pair_ranges):
                if ab + ac + bc > 2 * total:
                    continue
                worth = (0, a, b, ab, c, ac, bc, total)
                games += 1
                for p1 in range(a, total - b - c + 1):
                    for p2 in range(b, total - p1 - c + 1):
                        prices = (p1, p2, total - p1 - p2)
                        core = all(demand(prices, s) >= worth[s] for s in range(8))
                        for order in orders:
                            best = threshold_payoffs(worth, prices, order)
                            assert best == deviation_oracle(worth, prices, order)
                            assert (best == prices) == core
                            equilibria += best == prices
                            checked += 1
    print(f"Three sellers: {games} games, {len(orders)} inclusion-monotone orders, "
          f"{checked} full-budget tests, {equilibria} equilibria, none outside the core.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so certificate assertions are enabled.")
    verify_witness()
    verify_shared_resources()
    verify_partial_sale()
    verify_three_seller_instances()
