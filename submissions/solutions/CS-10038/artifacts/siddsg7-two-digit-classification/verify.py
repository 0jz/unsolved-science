"""Certify the two-digit catalog classification using exact integer frontiers."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from math import comb
from pathlib import Path


MAX_BASE = 4096
MAX_TERNARY_LENGTH = 60
MAX_CERTIFICATE_DEPTH = 25


def allowed(number, base, digits):
    while number:
        number, digit = divmod(number, base)
        if digit not in digits:
            return False
    return True


def prefix_possible(prefix, place, base, digits):
    """Could any completion of this prefix have a compatible square prefix?"""
    denominator = base - 1
    upper_numerator = prefix * denominator + digits[-1]
    prefix_min, prefix_max = place // base, place - 1
    for scale in (1, base):
        lo = max(prefix_min, prefix * prefix * scale // place)
        hi = min(prefix_max, upper_numerator**2 * scale // (denominator**2 * place))
        if place == base:
            if any(lo <= digit <= hi for digit in digits):
                return True
        elif place == base * base:
            a, b = digits
            if any(lo <= value <= hi for value in (a * base + a, a * base + b, b * base + a, b * base + b)):
                return True
        elif any(allowed(value, base, digits) for value in range(lo, hi + 1)):
            return True
    return False


def extend_prefixes(prefixes, place, base, digits):
    result = []
    for prefix in prefixes:
        for digit in digits:
            candidate = prefix * base + digit
            if prefix_possible(candidate, place * base, base, digits):
                result.append(candidate)
    return result


def extend_suffixes(suffixes, place, base, digits):
    result = []
    for suffix in suffixes:
        for digit in digits:
            candidate = suffix + digit * place
            if candidate ** 2 // place % base in digits:
                result.append(candidate)
    return result


def units_compatible_alphabets(base):
    possible = set()
    for digit in range(1, base):
        square_units = digit * digit % base
        if square_units == digit:
            for other in range(1, base):
                if other != digit:
                    possible.add(tuple(sorted((other, digit))))
        elif square_units:
            possible.add(tuple(sorted((digit, square_units))))
    return possible


def certify_pair(base, digits):
    prefixes, suffixes = [0], [0]
    place = 1
    solutions = []
    for length in range(1, MAX_CERTIFICATE_DEPTH + 1):
        suffixes = extend_suffixes(suffixes, place, base, digits)
        if not suffixes:
            return solutions, length, "suffix"
        prefixes = extend_prefixes(prefixes, place, base, digits)
        if not prefixes:
            return solutions, length, "prefix"
        shortest = min((prefixes, suffixes), key=len)
        solutions.extend(n for n in shortest if allowed(n * n, base, digits))
        place *= base
    raise RuntimeError(f"No exhaustion certificate for base {base}, digits {digits}.")


def ternary_bounded(max_length):
    prefixes, suffixes = [[0]], [[0]]
    digits = (1, 2)
    for length in range((max_length + 1) // 2):
        place = 3**length
        prefixes.append(extend_prefixes(prefixes[-1], place, 3, digits))
        suffixes.append(extend_suffixes(suffixes[-1], place, 3, digits))
    solutions = []
    candidates = 0
    for length in range(1, max_length + 1):
        suffix_length = length // 2
        place = 3**suffix_length
        left, right = prefixes[length - suffix_length], suffixes[suffix_length]
        candidates += len(left) * len(right)
        for prefix in left:
            start = prefix * place
            for suffix in right:
                n = start + suffix
                # The low digits have already been verified by the suffix frontier.
                if allowed(n * n // place, 3, digits):
                    solutions.append(n)
    return sorted(solutions), candidates


def brute_counting_mask(base, limit):
    """Independent complete enumeration of short numbers and their digit unions."""
    def mask(value):
        bits = 0
        while value:
            bits |= 1 << (value % base)
            value //= base
        return bits

    return {n for n in range(1, limit) if bin(mask(n) | mask(n * n)).count("1") <= 2}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-base", type=int, default=MAX_BASE)
    parser.add_argument("--ternary-length", type=int, default=MAX_TERNARY_LENGTH)
    parser.add_argument("--write-nonzero-csv", type=Path)
    args = parser.parse_args()
    if not 10 <= args.max_base <= MAX_BASE or not 12 <= args.ternary_length <= MAX_TERNARY_LENGTH:
        parser.error("Use a maximum base in 10–4096 and ternary length in 12–60.")

    stop_counts = Counter()
    shown_bases = (4, 5, 7, 10)
    shown = {}
    total_solutions = eligible_count = exhaustive_checks = 0
    long_solutions = []
    canonical_hash = sha256()
    output_rows = ["base,n\n"] if args.write_nonzero_csv else None
    canonical_hash.update(b"base,n\n")
    for base in range(4, args.max_base + 1):
        found = set()
        candidates = units_compatible_alphabets(base)
        eligible_count += len(candidates)
        for digits in candidates:
            solutions, depth, reason = certify_pair(base, digits)
            found.update(solutions)
            stop_counts[depth, reason] += 1
        if base <= 36:
            want = {n for n in found if n < base**3} | {1, base, base**2}
            assert brute_counting_mask(base, base**3) == want
            exhaustive_checks += base**3 - 1
        if base in shown_bases:
            shown[base] = sorted(found)
        long_solutions.extend([base, n] for n in sorted(found) if n >= base**2)
        total_solutions += len(found)
        for n in sorted(found):
            row = f"{base},{n}\n"
            canonical_hash.update(row.encode("ascii"))
            if output_rows is not None:
                output_rows.append(row)

    ternary, ternary_candidates = ternary_bounded(args.ternary_length)
    first_ternary = {n for n in ternary if n < 3**12} | {3**k for k in range(12)}
    assert brute_counting_mask(3, 3**12) == first_ternary
    exhaustive_checks += 3**12 - 1
    assert shown[4] == [1, 5, 37, 165]
    assert shown[10] == [1, 2, 3, 5, 6, 11]
    assert long_solutions == [[4, 37], [4, 165], [5, 34], [7, 285]]
    assert ternary == [1, 2, 4, 5, 7, 22, 43, 131, 394]
    if output_rows is not None:
        args.write_nonzero_csv.write_bytes("".join(output_rows).encode("ascii"))

    total_pairs = comb(args.max_base, 3) - 1
    print(json.dumps({
        "complete_bases": [4, args.max_base],
        "nonzero_digit_alphabets_total": total_pairs,
        "nonzero_digit_alphabets_pruned_by_units": total_pairs - eligible_count,
        "frontier_exhaustion_counts": [
            {"depth": depth, "direction": direction, "alphabets": count}
            for (depth, direction), count in sorted(stop_counts.items())
        ],
        "nonzero_alphabet_solutions_total": total_solutions,
        "nonzero_alphabet_solutions_csv_sha256": canonical_hash.hexdigest(),
        "solutions_with_three_or_more_digits_and_no_zero": long_solutions,
        "examples_by_base_with_no_zero": shown,
        "base3_bounded": {
            "maximum_length": args.ternary_length,
            "largest_number_checked": 3**args.ternary_length - 1,
            "frontier_candidate_squares": ternary_candidates,
            "solutions_with_no_zero": ternary,
        },
        "independent_small_integer_checks": exhaustive_checks,
    }, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
