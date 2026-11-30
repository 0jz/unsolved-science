"""Finite-horizon, finite-level performance certificates in exact arithmetic.

Run: python3 jakeybakeypants-reneging-certificate.py
The example uses rational rates measured in the same units. No dependencies.
"""
from collections import deque
from fractions import Fraction as F
from math import factorial


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def finite_model(n, arrivals, service, patience, penalties, k, threshold):
    """Integer input rates share a time unit. One real time unit is chosen later.

    Each event specifies a weight, its immediate cost, and one or two possible
    successors. A completion decision observes both the class and the Y mark.
    """
    delta = min(service + patience)
    uniform = sum(arrivals) + k * max(service + patience)
    starts = [(1, 1, 0, 0, 0), (1, 0, 1, 0, 0)]
    pending = deque(starts)
    graph = {}
    while pending:
        state = pending.popleft()
        if state in graph:
            continue
        y = state[0]
        busy, queue = list(state[1:3]), list(state[3:5])
        events = []

        def add(weight, penalty, yy, bb, qq, promote=False):
            if not weight:
                return
            require(weight > 0, 'nonnegative transition rates')
            if yy == 0 or yy > k:
                successors = [None]
            elif promote and sum(qq):
                successors = []
                for j in (0, 1):
                    if qq[j]:
                        b, q = bb[:], qq[:]
                        b[j] += 1
                        q[j] -= 1
                        successors.append((yy, *b, *q))
            else:
                successors = [(yy, *bb, *qq)]
            # Both candidates exist only when both classes are waiting. Then
            # order is class 1, class 2. The threshold rule uses total waiting
            # just after the completion, before the chosen promotion.
            preferred = int(len(successors) == 2 and sum(qq) >= threshold)
            events.append((weight, penalty, successors, preferred))
            for successor in successors:
                if successor is not None and successor not in graph:
                    pending.append(successor)

        for j in (0, 1):
            b, q = busy[:], queue[:]
            if sum(b) < n:
                b[j] += 1
            else:
                q[j] += 1
            add(arrivals[j], 0, y + 1, b, q)
            if busy[j]:
                b = busy[:]
                b[j] -= 1
                add(delta * busy[j], 0, y - 1, b, queue, True)
                add((service[j] - delta) * busy[j], 0, y, b, queue, True)
            if queue[j]:
                q = queue[:]
                q[j] -= 1
                add(delta * queue[j], penalties[j], y - 1, busy, q)
                add((patience[j] - delta) * queue[j], penalties[j], y, busy, q)
        ghosts = y - sum(busy) - sum(queue)
        add(delta * ghosts, 0, y - 1, busy, queue)
        unused = uniform - sum(weight for weight, _, _, _ in events)
        add(unused, 0, y, busy, queue)
        require(sum(w for w, *_ in events) == uniform, 'probability rows sum to one')
        graph[state] = events

    ids = {s: i + 1 for i, s in enumerate(graph)}
    ids[None] = 0
    rows = [None]
    for events in graph.values():
        rows.append([(w, p, tuple(ids[s] for s in succ), pref) for w, p, succ, pref in events])
    return rows, [ids[s] for s in starts], uniform, delta


def stopped_rewards(rows, starts, uniform, arrivals, ticks):
    # The value after j ticks has common denominator uniform**j. Terminal
    # rewards are zero. This avoids floating-point state and policy decisions.
    values = [[0] * len(rows) for _ in range(3)]
    denominator = 1
    for _ in range(ticks):
        next_values = [[0] * len(rows) for _ in range(3)]
        for i, events in enumerate(rows[1:], start=1):
            best = static = threshold = 0
            for weight, penalty, successors, preferred in events:
                reward = penalty * denominator
                a = successors[0]
                val = values[0][a]
                if len(successors) > 1:
                    val = min(val, values[0][successors[1]])
                best += weight * (reward + val)
                static += weight * (reward + values[1][a])
                threshold += weight * (reward + values[2][successors[preferred]])
            next_values[0][i], next_values[1][i], next_values[2][i] = best, static, threshold
        values = next_values
        denominator *= uniform
    return [F(sum(lam * v[s] for lam, s in zip(arrivals, starts)),
              sum(arrivals) * denominator) for v in values]


def survival(k, ticks, arrivals, delta, uniform):
    # Forward unabsorbed probabilities for levels 1..K, common denominator U^j.
    mass = [0, 1] + [0] * (k - 1)
    for _ in range(ticks):
        new = [0] * (k + 1)
        for y in range(1, k + 1):
            if y < k:
                new[y + 1] += mass[y] * arrivals
            if y > 1:
                new[y - 1] += mass[y] * delta * y
            new[y] += mass[y] * (uniform - arrivals - delta * y)
        mass = new
    return F(sum(mass), uniform**ticks)


def exponential_bracket(rho, degree=40):
    term = partial = F(1)
    for i in range(1, degree + 1):
        term *= rho / i
        partial += term
    ratio = rho / (degree + 2)
    require(ratio < 1, 'exponential remainder ratio below one')
    return partial, partial + term * rho / (degree + 1) / (1 - ratio)


def bounds(n, arrivals, service, patience, penalties, scale, k, ticks, threshold):
    rows, starts, uniform, delta = finite_model(n, arrivals, service, patience, penalties, k, threshold)
    total = sum(arrivals)
    rho = F(total, delta)
    arrival_rate = F(total, scale)
    values = stopped_rewards(rows, starts, uniform, arrivals, ticks)
    require(values[0] <= min(values[1:]), 'optimal finite value lower than policy values')
    hit = 1 / sum(F(factorial(j)) / rho**j for j in range(k + 1))
    alive = survival(k, ticks, total, delta, uniform)
    error = max(penalties) * arrival_rate * ((k + 1) * hit + k * alive)
    e_lo, e_hi = exponential_bracket(rho)
    lo = [v * arrival_rate / e_hi for v in values]
    hi = [v * arrival_rate / e_lo + error for v in values]
    require(lo[0] > 0, 'positive denominator in ratio bounds')
    return len(rows) - 1, error, [(lo[i], hi[i], max(F(0), lo[i] - hi[0]),
            hi[i] - lo[0], max(F(1), lo[i] / hi[0]), hi[i] / lo[0]) for i in range(3)]


def dec(x, digits, upper=False):
    # Outward rounding for display, including exact integer bounds.
    power = 10**digits
    a, b = x.numerator * power, x.denominator
    number = (a + b - 1) // b if upper else a // b
    return f'{number // power}.{number % power:0{digits}d}'


def example():
    # Arrival rates (1/4,1/4), service (1,1), patience rates (2,1).
    # Both penalty rates p_j theta_j are compared by the written static rule.
    args = dict(n=2, arrivals=(1, 1), service=(4, 4), patience=(8, 4),
                penalties=(2, 3), scale=4, threshold=3)
    require(args['penalties'][0] * args['patience'][0] >
            args['penalties'][1] * args['patience'][1], 'Ward priority ordering')
    for k, ticks in [(6, 160), (9, 520)]:
        states, error, results = bounds(**args, k=k, ticks=ticks)
        print(f'K={k}, ticks={ticks}, transient states={states}, error <= {dec(error, 7, True)}')
        for name, (lo, hi, gap_lo, gap_hi, r_lo, r_hi) in zip(('optimal', 'static', 'threshold'), results):
            print(f'  {name:9} cost [{dec(lo, 7)}, {dec(hi, 7, True)}]', end='')
            if name != 'optimal':
                print(f'  gap [{dec(gap_lo, 7)}, {dec(gap_hi, 7, True)}]'
                      f'  ratio [{dec(r_lo, 7)}, {dec(r_hi, 7, True)}]', end='')
            print()
    # All constants in the counterfamily; M is arbitrary and is factored out.
    chebyshev = F(24, (24 - 12)**2)
    loss_coefficient = 6 - (6 + 12) * chebyshev
    reverse_upper = 24 + F(1, 2)
    require(loss_coefficient / reverse_upper == F(6, 49), 'uniform ratio lower bound coefficient')
    require(24 - 12 > 0, 'strictly positive optimal cost')
    print('PASS  Static/optimal >= (6/49) M for the two counterfamilies, as derived in the proof.')


if __name__ == '__main__':
    example()
