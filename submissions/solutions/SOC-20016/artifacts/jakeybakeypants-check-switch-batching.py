#!/usr/bin/env python3
"""Check the integer and rational inequalities in the growing-depth proof."""

from fractions import Fraction
from math import isqrt


C = 108
K = 144
P = 34


def ceil_ratio(num, den):
    return (num + den - 1) // den


def ceil_log2(value):
    integer_ceiling = ceil_ratio(value.numerator, value.denominator)
    return (integer_ceiling - 1).bit_length()


def floor_with_margin(mean, square_margin):
    """Return floor(mean - sqrt(square_margin)) without approximation."""
    count = mean.numerator // mean.denominator - isqrt(square_margin)
    distance = mean - count
    if distance < 0 or distance * distance < square_margin:
        count -= 1
    return count


def check(n, gap):
    load = 1 - gap
    bits = ceil_log2(1 / gap)
    log_size = ceil_log2(Fraction(K * n * 2**bits))
    depth = bits.bit_length() - 3
    block_exponents = [
        P + (2 * bits - ceil_ratio(bits, 2**level)) + 2 * (level + 1 - depth) - 2
        for level in range(depth)
    ]
    totals = [log_size * 2**exponent for exponent in block_exponents]
    lengths = [totals[0]] + [
        new // old for old, new in zip(totals, totals[1:])
    ]
    final = totals[-1]
    assert bits >= 32 and depth >= 3 and 2 * depth <= bits
    assert 8 * 2**(depth - 1) <= bits < 16 * 2**(depth - 1)
    assert all(new == old * ratio and ratio >= K
               for old, new, ratio in zip(totals, totals[1:], lengths[1:]))
    assert totals[0] >= K * 2**20 * log_size
    assert bits <= log_size and 2**bits * gap <= 2
    assert K**2 * log_size <= final * gap**2 <= 2**34 * log_size
    assert n <= 2**log_size and final <= 2**(8 * log_size)
    assert 2 * final**2 <= 2**(40 * log_size)
    assert 4 * n**3 * final <= log_size * 2**(21 * log_size)

    offered = load * totals[0]
    leftovers = []
    service_counts = []
    for level, slots in enumerate(totals[:-1]):
        square_margin = C**2 * slots * log_size
        service = floor_with_margin(offered, square_margin)
        leftover = offered - service
        assert service > 0
        assert leftover**2 >= square_margin
        assert leftover < 1 or (leftover - 1)**2 < square_margin
        assert leftover**2 <= (C + 1)**2 * slots * log_size
        assert offered > 8 * leftover
        assert slots - sum(
            (slots // totals[prior]) * reserved
            for prior, reserved in enumerate(service_counts + [service])
        ) == gap * slots + leftover
        service_counts.append(service)
        leftovers.append(leftover)
        offered = lengths[level + 1] * leftover

    assert sum(
        leftovers[index] / (2 * load * totals[index]) for index in range(depth - 2)
    ) < 1
    for level, slots in enumerate(totals[:-1]):
        leftover = leftovers[level]
        offered = load * slots if level == 0 else lengths[level] * leftovers[level - 1]
        omitted = sum(
            slots * leftovers[index] / (2 * totals[index])
            for index in range(level, depth - 2)
        )
        mean = offered - omitted
        original = load * slots - omitted
        assert omitted <= 5 * leftover / 9
        assert mean >= 24 * leftover / 9
        assert mean - leftover / 3 >= service_counts[level]
        assert mean >= 4608 * log_size
        assert leftover / 9 <= original <= slots
        assert leftover**2 >= 243 * 48 * original * log_size

    final_service = gap * final + lengths[-1] * leftovers[-1]
    assert final_service.denominator == 1
    assert final_service + sum(
        (final // slots) * service
        for slots, service in zip(totals, service_counts)
    ) == final
    assert 64 * final * log_size <= (load * final)**2
    assert Fraction(9, K) + gap / K**2 <= Fraction(1, 2)
    for level in range(1, depth):
        scale = Fraction(2**(bits + level + 1), 2**depth)
        assert (lengths[level] * leftovers[level - 1])**2 <= (
            (C + 1)**2 * 2**(P + 1) * log_size**2 * scale**2
        )
    population_bound = n * (
        2 * totals[0]
        + 4 * sum(lengths[level] * leftovers[level - 1] for level in range(1, depth - 1))
        + 5 * lengths[-1] * leftovers[-1]
        + 132 * log_size / gap
        + gap * final
    )
    assert population_bound <= 2**37 * n * log_size / gap
    return depth, final.bit_length()


def main():
    port_counts = (2, 3, 17, 1024, 10**9, 2**500)
    exponents = (32, 33, 63, 64, 65, 127, 128, 129, 257, 512, 1024)
    gaps = sorted({
        multiplier / 2**power
        for power in exponents
        for multiplier in (Fraction(1), Fraction(4, 5), Fraction(5, 7))
    })
    # At the largest nominal gap, use only points in the proved near-critical regime.
    gaps = [gap for gap in gaps if gap <= Fraction(1, 2**32)]
    cases = [check(n, gap) for n in port_counts for gap in gaps]
    print(f"PASS: {len(cases)} exact rational parameter cases")
    print(f"maximum batching depth: {max(depth for depth, _ in cases)}")
    print(f"largest final block bit length: {max(bits for _, bits in cases)}")
    print("checked factor-test margins, slot accounting, terminal slack, and backlog envelope")


if __name__ == "__main__":
    main()
