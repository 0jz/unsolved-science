from fractions import Fraction
from math import comb

N = 21
ZERO = Fraction(0)
ONE = Fraction(1)


def count_law(abiotic, biotic):
    # Calibrated binary methane response: it depends on total abundance, not origin.
    assert ZERO <= abiotic and ZERO <= biotic and abiotic + biotic <= ONE
    p = Fraction(1, 5) + Fraction(3, 5) * (abiotic + biotic)
    return tuple(comb(N, k) * p**k * (ONE - p)**(N - k) for k in range(N + 1))


def positive_rate(law):
    return sum(law[N // 2 + 1:])


def main():
    low_abiotic = count_law(ZERO, ZERO)
    high_biotic = count_law(ZERO, ONE)
    high_abiotic = count_law(ONE, ZERO)
    assert all(sum(law) == ONE for law in (low_abiotic, high_biotic, high_abiotic))

    # Exact expected scores for an illustrative simulator, not the pending adapter.
    baseline = Fraction(1, 2)
    tpr = positive_rate(high_biotic)
    fpr_benchmark = positive_rate(low_abiotic)
    score = (tpr + ONE - fpr_benchmark) / 2
    fpr_abiotic = positive_rate(high_abiotic)
    stress_score = (tpr + ONE - fpr_abiotic) / 2
    tv = sum(abs(a - b) for a, b in zip(high_abiotic, high_biotic)) / 2
    optimal_stress_score = (ONE + tv) / 2

    assert score > Fraction(99, 100) and score > baseline
    assert fpr_abiotic == tpr and fpr_abiotic > Fraction(99, 100)
    assert tv == ZERO and stress_score == optimal_stress_score == baseline
    print(f'Illustrative simulator balanced accuracy: {float(score):.6f}')
    print(f'Constant baseline balanced accuracy: {float(baseline):.6f}')
    print(f'Simulator abiotic false-positive rate: {float(fpr_benchmark):.6f}')
    print(f'Matched-abundance abiotic false-positive rate: {float(fpr_abiotic):.6f}')
    print(f'Matched-abundance total variation: {tv} exactly')
    print(f'Matched-abundance balanced accuracy, even for the optimal count-based rule: {float(optimal_stress_score):.6f}')


if __name__ == '__main__':
    main()
