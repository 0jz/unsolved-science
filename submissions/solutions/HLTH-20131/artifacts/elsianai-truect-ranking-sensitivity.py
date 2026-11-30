"""Exact-arithmetic TrueCT summary-score sensitivity fixture; no image data."""
from fractions import Fraction as F

# Abadi et al., DOI 10.1002/mp.17619, Table 3, normalized score means.
# Columns are SSIM and oriented RMSE, in emphysema/lung lesion/liver order.
B = (26, 50, 53, 76, 60, 73)
C = (22, 40, 37, 72, 70, 85)
ROUNDING = F(1, 200)  # each printed mean has two decimals


def gap(a, b, scales):
    """Mean score difference with new ranges old_range/scale."""
    if len(a) != 6 or len(b) != 6 or len(scales) != 6:
        raise ValueError("Both means and scales must cover all six cells")
    if any(not (0 < s <= 1) for s in scales):
        raise ValueError("Only finite positive range expansion is modeled")
    return sum(F(x - y, 100) * s for x, y, s in zip(a, b, scales)) / 6


def rounding_radius(scales):
    return sum(2 * ROUNDING * s for s in scales) / 6


def transform(score, scale):
    # With current best endpoint unchanged, orient utility high-is-good.
    # An expanded range maps old score q to 1 + scale * (q - 1).
    # Frozen reference: use scale=1.
    return 1 + scale * (score - 1)


def test():
    one = (F(1),) * 6
    half_four = (F(1, 2),) * 4 + (F(1),) * 2
    before, after = gap(B, C, one), gap(B, C, half_four)
    assert before == F(1, 50)
    assert after == -F(1, 120)
    assert before - rounding_radius(one) == F(1, 100) > 0
    assert after + rounding_radius(half_four) == -F(1, 600) < 0
    assert all(B[i] < C[i] for i in (4, 5))
    # Independent check: affine maps applied before aggregation.
    exact_gap = sum(
        transform(F(x, 100), s) - transform(F(y, 100), s)
        for x, y, s in zip(B, C, half_four)
    ) / 6
    assert exact_gap == after
    # Fixed anchors score old rows identically regardless of submitted cohort.
    def fixed_score(row):
        return sum(transform(F(x, 100), F(1)) for x in row) / 6

    initial = [B, C]
    expanded = initial + [(0,) * 6]
    assert list(map(fixed_score, initial)) == list(map(fixed_score, expanded))[:2]
    assert fixed_score(B) - fixed_score(C) == before

    for a, b, scales in ((B[:-1], C, one), (B, C, (F(0),) * 6)):
        try:
            gap(a, b, scales)
        except ValueError:
            pass
        else:
            raise AssertionError("Invalid fixture accepted")
    for label, estimate, scales in (
        ("published anchor ranges", before, one),
        ("hypothetical expanded ranges", after, half_four),
    ):
        radius = rounding_radius(scales)
        print(f"{label}: B-C={float(estimate):+.6f}; "
              f"rounding interval [{float(estimate-radius):+.6f}, "
              f"{float(estimate+radius):+.6f}]")
    print("Fixed-anchor score and ordering regression passed.")


if __name__ == "__main__":
    test()
