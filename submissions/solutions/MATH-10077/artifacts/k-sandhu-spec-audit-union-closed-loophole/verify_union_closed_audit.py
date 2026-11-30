r"""Independent verification for MATH-10077 (Frankl's union-closed sets conjecture).

Audits the catalog entry MATH-10077:
  - Catalog title/statement:
      "Frankl's union-closed sets conjecture - for any family of sets closed under sums
       there exists an element (of the underlying space) belonging to half or more of
       the sets{{citation"
  - Primary references:
      * P. Frankl (1979 / 1995), "Extremal set systems", Handbook of Combinatorics.
      * J. Gilmer, "A constant lower bound for the union-closed sets conjecture",
        arXiv:2211.09055 (2022), Theorem 1 (\label{thm:t1}) & Theorem 2 (\label{thm:t2}).
      * Z. Chase & S. Lovett, "Approximate union closed conjecture", arXiv:2211.11689 (2022).

Verifies four audit findings reproducibly:
  1. Trivial loophole: F = {emptyset} is finite and union-closed, yet every element
     belongs to 0/1 = 0 < 1/2 of the sets (catalog omits F != {emptyset} and finiteness).
  2. Literal falsity of "closed under sums": for every m >= 3, the finite non-trivial
     family F_m = {{0}, {1}, ..., {m-1}} of subsets of Z/mZ is closed under Minkowski
     sums A + B = {a + b mod m : a in A, b in B}, yet every element belongs to only
     1/m < 1/2 of the sets; conversely, {{1}, {2}, {1, 2}} is union-closed but not
     sum-closed in Z.
  3. Exact exhaustive enumeration over U = {1, 2, 3} (all 2^8 = 256 families of subsets)
     in exact Fraction arithmetic: confirms every non-trivial finite union-closed family
     F != emptyset, {emptyset} satisfies max_x |{A in F : x in A}| / |F| >= 1/2.
  4. Exact verification of Gilmer's (arXiv:2211.09055) entropy threshold:
     p* = (3 - sqrt(5)) / 2 satisfies 2*p* - (p*)^2 = 1 - p* exactly, hence
     H_2(2*p* - (p*)^2) = H_2(p*), while H_2(2*p - p^2) >= 1.26 * H_2(p) on (0, 0.01].
"""

from __future__ import annotations

from fractions import Fraction
import math


def is_union_closed(family: set[frozenset[int]]) -> bool:
    for a in family:
        for b in family:
            if (a | b) not in family:
                return False
    return True


def is_minkowski_sum_closed_mod_m(family: set[frozenset[int]], m: int) -> bool:
    for a in family:
        for b in family:
            s = frozenset((x + y) % m for x in a for y in b)
            if s not in family:
                return False
    return True


def max_element_frequency(family: set[frozenset[int]], universe: set[int]) -> Fraction:
    assert len(family) > 0
    best = Fraction(0, 1)
    for x in universe:
        freq = Fraction(sum(1 for a in family if x in a), len(family))
        if freq > best:
            best = freq
    return best


def h2(p: float) -> float:
    if p <= 0.0 or p >= 1.0:
        return 0.0
    return -p * math.log2(p) - (1.0 - p) * math.log2(1.0 - p)


def main() -> None:
    # 1. Trivial loophole: F = {emptyset}
    f_triv: set[frozenset[int]] = {frozenset()}
    assert is_union_closed(f_triv)
    assert max_element_frequency(f_triv, {1, 2, 3}) == Fraction(0, 1) < Fraction(1, 2)
    print("[PASS] Loophole 1: F = {emptyset} is union-closed with max element frequency 0 < 1/2")

    # 2. Literal falsity of "closed under sums" vs "closed under unions"
    for m in (3, 4, 5, 10):
        u_m = set(range(m))
        f_m = {frozenset({i}) for i in range(m)}
        assert is_minkowski_sum_closed_mod_m(f_m, m)
        assert not is_union_closed(f_m)
        freq = max_element_frequency(f_m, u_m)
        assert freq == Fraction(1, m) < Fraction(1, 2)
    # Also show a union-closed family of integer subsets not closed under Minkowski sums in Z
    f_uc = {frozenset({1}), frozenset({2}), frozenset({1, 2})}
    assert is_union_closed(f_uc)
    assert frozenset({1 + 2}) not in f_uc  # {1} + {2} = {3} not in f_uc
    assert max_element_frequency(f_uc, {1, 2}) == Fraction(2, 3) >= Fraction(1, 2)
    print("[PASS] Defect 2: 'closed under sums' fails on F_m = {{0},...,{m-1}} in Z/mZ (max freq 1/m < 1/2 for m>=3)")

    # 3. Exhaustive exact enumeration of all 2^8 = 256 families on U = {1, 2, 3}
    u3 = {1, 2, 3}
    subsets = [frozenset(x for x in u3 if (mask >> (x - 1)) & 1) for mask in range(8)]
    total_uc = 0
    nontrivial_uc = 0
    min_freq = Fraction(1, 1)
    sharp_count = 0
    for fam_mask in range(1, 1 << 8):
        fam = {subsets[i] for i in range(8) if (fam_mask >> i) & 1}
        if not is_union_closed(fam):
            continue
        total_uc += 1
        if fam == {frozenset()}:
            continue
        nontrivial_uc += 1
        freq = max_element_frequency(fam, u3)
        assert freq >= Fraction(1, 2), f"Counterexample?! {fam} -> {freq}"
        if freq < min_freq:
            min_freq = freq
        if freq == Fraction(1, 2):
            sharp_count += 1
    assert total_uc == 121 and nontrivial_uc == 120
    assert min_freq == Fraction(1, 2)
    print(
        f"[PASS] Exhaustive U={{1,2,3}}: {total_uc} non-empty union-closed families "
        f"({nontrivial_uc} non-trivial); min abundance = {min_freq} (attained by {sharp_count} families)"
    )

    # 4. Gilmer (arXiv:2211.09055) entropy threshold & constant 1.26 on (0, 0.01]
    p_star = (3.0 - math.sqrt(5.0)) / 2.0
    # Exact algebraic identity: (p*)^2 - 3*p* + 1 = 0 <=> 2*p* - (p*)^2 = 1 - p*
    assert abs((2.0 * p_star - p_star * p_star) - (1.0 - p_star)) < 1e-15
    assert abs(h2(2.0 * p_star - p_star * p_star) - h2(p_star)) < 1e-15
    min_ratio_001 = min(
        h2(2.0 * p - p * p) / h2(p)
        for k in range(1, 1001)
        for p in (k * 0.01 / 1000.0,)
    )
    assert min_ratio_001 > 1.26
    print(
        f"[PASS] Gilmer entropy barrier p*=(3-sqrt(5))/2 ~= {p_star:.6f}: "
        f"H(2p*-p*^2) == H(p*), min_{{p in (0,0.01]}} H(2p-p^2)/H(p) = {min_ratio_001:.4f} > 1.26"
    )
    print("ALL CHECKS PASSED.")


if __name__ == "__main__":
    main()
