"""Exact finite checks for both directions of the square-block construction."""
from fractions import Fraction
from math import ceil, isqrt


def check(shift, epochs=4):
    direction = 1 if shift > 0 else -1
    target = abs(shift)
    terms, base, packets = [], [], []
    packet, mass = [], Fraction(0)
    k = 0
    while len(packets) < epochs + 1:
        k += 1
        square = isqrt(k) ** 2 == k
        count = k if square else 1
        start = len(terms)
        step = Fraction(1, k)
        terms.extend([step] * count + [-step] * count)
        for i in range(count):
            positive = start + i
            negative = positive + count
            base.extend((positive, negative))
            if square and mass < target:
                packet.append(positive if direction > 0 else negative)
                mass += step
        if mass >= target:
            packets.append(packet)
            packet, mass = [], Fraction(0)

    rank = {idx: i + 1 for i, idx in enumerate(base)}
    used, components, peak = set(), 0, 0
    value = Fraction(0)

    def emit(idx):
        nonlocal value, components, peak
        assert idx not in used
        components += 1 - int(idx - 1 in used) - int(idx + 1 in used)
        used.add(idx)
        value += terms[idx]
        peak = max(components, peak)
        assert components <= 2 + 2 * ceil(target)

    for idx in packets[0]:
        emit(idx)
    position, base_value = 0, Fraction(0)
    for old, new in zip(packets, packets[1:]):
        old_set = set(old)
        a = sum(abs(terms[i]) for i in old)
        b = sum(abs(terms[i]) for i in new)
        mesh = max(abs(terms[i]) for i in new)
        consumed, added = Fraction(0), Fraction(0)
        cursor = 0
        finish = max(rank[i] for i in old)
        assert min(rank[i] for i in new) > finish
        while position < finish:
            idx = base[position]
            position += 1
            base_value += terms[idx]
            if idx in old_set:
                consumed += abs(terms[idx])
            else:
                emit(idx)
            while cursor < len(new) and added + abs(terms[new[cursor]]) <= consumed * b / a:
                emit(new[cursor])
                added += abs(terms[new[cursor]])
                cursor += 1
            reserve = direction * (value - base_value)
            assert target - mesh <= reserve <= max(a, b)
        assert consumed == a and added == b
        assert used == set(base[:finish]) | set(new)
    return position, peak


if __name__ == "__main__":
    for shift in (Fraction(2, 3), Fraction(-3, 4), Fraction(7, 3), Fraction(-7, 3)):
        steps, peak = check(shift)
        print(f"Shift {shift}: {steps} base steps checked; peak {peak} intervals")
