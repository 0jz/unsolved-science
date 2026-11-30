"""Verify the cleared matrix Cayley identity over Z<X,Y>."""

from collections import Counter


def product(left, right):
    result = Counter()
    for left_word, left_coefficient in left.items():
        for right_word, right_coefficient in right.items():
            result[left_word + right_word] += left_coefficient * right_coefficient
    return result


def main():
    # The empty word is the identity. X and Y do not commute.
    one_plus_x = {"": 1, "X": 1}
    one_minus_x = {"": 1, "X": -1}
    one_plus_y = {"": 1, "Y": 1}
    one_minus_y = {"": 1, "Y": -1}
    defect = {"": 2, "YX": -2}

    difference = product(one_minus_y, one_plus_x)
    difference.update(product(one_plus_y, one_minus_x))
    difference.subtract(defect)
    nonzero = {word: value for word, value in difference.items() if value}
    if nonzero:
        raise SystemExit(f"[FAIL] Nonzero coefficients: {nonzero}")
    print("[PASS] Cleared Cayley identity in the free associative ring Z<X,Y>")


if __name__ == "__main__":
    main()
