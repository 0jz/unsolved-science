#!/usr/bin/env python3
"""Independent verification script for MATH-10501 spec_audit.

Verifies finite-scale instances of the Erdos sumset conjecture (proved by
Moreira, Richter, and Robertson, Ann. of Math. 189(2):605-652, 2019,
arXiv:1803.00498, Theorem 1.2), the B+B vs. B+C parity obstruction, and the
shift-correlation lower bound underpinning the ultrafilter/Folner strategy.
"""

from __future__ import annotations

import math
import random
from typing import Iterable, List, Set, Tuple


def find_sumset_witness(
    A: Set[int], N: int, min_b: int, min_c: int, max_c_candidates: int = 300
) -> Tuple[List[int], List[int]]:
    """Greedily construct finite B, C subset {1..N} with |B|>=min_b, |C|>=min_c, B+C subset A.

    Uses iterative translate intersections A_k = cap_{c in C_k} (A - c), which is the
    finite-scale analogue of the shift-intersection mechanism in Moreira-Richter-Robertson.
    """
    # Start from elements c in {1..N//2} maximizing |A cap (A - c)|.
    candidates = list(range(1, min(N // 2, max_c_candidates) + 1))
    best_c = max(candidates, key=lambda c: sum(1 for x in A if (x - c) > 0 and (x - c) in A or (x + c) in A))
    # More directly: B must lie in cap_{c in C} (A - c) intersected with {1..N}.
    # Start with c1 maximizing |(A - c1) cap {1..N}|.
    def shift_back(c: int) -> Set[int]:
        return {a - c for a in A if a > c}

    c1 = max(candidates, key=lambda c: len(shift_back(c)))
    C = [c1]
    B_pool = shift_back(c1)

    while len(C) < min_c:
        # Choose next c > C[-1] maximizing |B_pool cap (A - c)|.
        next_candidates = [c for c in range(C[-1] + 1, N // 2) if c not in C]
        if not next_candidates:
            break
        # Sample deterministically if pool is large to keep runtime fast.
        if len(next_candidates) > max_c_candidates:
            step = max(1, len(next_candidates) // max_c_candidates)
            next_candidates = next_candidates[::step]
        best_next = max(next_candidates, key=lambda c: len(B_pool & shift_back(c)))
        new_pool = B_pool & shift_back(best_next)
        if len(new_pool) < min_b:
            break
        C.append(best_next)
        B_pool = new_pool

    B = sorted(B_pool)[:min_b]
    return B, C


def verify_sumset(A: Set[int], B: Iterable[int], C: Iterable[int]) -> None:
    B_list = list(B)
    C_list = list(C)
    assert len(set(B_list)) == len(B_list), "B must have distinct elements"
    assert len(set(C_list)) == len(C_list), "C must have distinct elements"
    assert all(b > 0 for b in B_list) and all(c > 0 for c in C_list), "B, C must be in N"
    for b in B_list:
        for c in C_list:
            assert (b + c) in A, f"Sum {b} + {c} = {b + c} not in A"


def check_shift_correlation(A: Set[int], N: int, max_shift: int = 200) -> float:
    """Compute average empirical density of A cap (A - m) over m in [1, max_shift]."""
    total = 0.0
    for m in range(1, max_shift + 1):
        inter = sum(1 for n in range(1, N - m + 1) if (n in A) and ((n + m) in A))
        total += inter / (N - m)
    return total / max_shift


def main() -> None:
    N = 4000
    print("=== MATH-10501 Verification: Erdos Sumset Conjecture (Moreira-Richter-Robertson 2019) ===")

    # 1. Arithmetic progression (density 1/5 = 0.20)
    A_ap = {n for n in range(1, N + 1) if n % 5 == 1}
    B_ap = [5 * k for k in range(1, 21)]
    C_ap = [5 * k + 1 for k in range(1, 21)]
    verify_sumset(A_ap, B_ap, C_ap)
    print(f"[PASS] Arithmetic progression (1 mod 5): density={len(A_ap)/N:.4f}, |B|={len(B_ap)}, |C|={len(C_ap)}")

    # 2. Beatty sequence floor(sqrt(2) * k) (density 1/sqrt(2) ~ 0.7071)
    A_beatty = set()
    k = 1
    while True:
        val = int(math.floor(math.sqrt(2.0) * k))
        if val > N:
            break
        A_beatty.add(val)
        k += 1
    B_b, C_b = find_sumset_witness(A_beatty, N, min_b=10, min_c=10)
    assert len(B_b) >= 10 and len(C_b) >= 10
    verify_sumset(A_beatty, B_b, C_b)
    print(f"[PASS] Beatty sequence floor(sqrt(2)*k): density={len(A_beatty)/N:.4f}, |B|={len(B_b)}, |C|={len(C_b)}")

    # 3. Bohr neighborhood {n : frac(n * sqrt(2)) < 0.25} (syndetic, non-periodic, density ~ 0.25)
    A_bohr = {n for n in range(1, N + 1) if (n * math.sqrt(2.0)) % 1.0 < 0.25}
    B_bohr, C_bohr = find_sumset_witness(A_bohr, N, min_b=10, min_c=10)
    assert len(B_bohr) >= 10 and len(C_bohr) >= 10
    verify_sumset(A_bohr, B_bohr, C_bohr)
    print(f"[PASS] Bohr neighborhood (frac(n*sqrt(2))<0.25): density={len(A_bohr)/N:.4f}, |B|={len(B_bohr)}, |C|={len(C_bohr)}")

    # 4. Pseudorandom dense set (fixed seed, p = 0.35)
    rng = random.Random(180300498)
    A_rand = {n for n in range(1, N + 1) if rng.random() < 0.35}
    B_r, C_r = find_sumset_witness(A_rand, N, min_b=6, min_c=6)
    assert len(B_r) >= 6 and len(C_r) >= 6
    verify_sumset(A_rand, B_r, C_r)
    avg_corr = check_shift_correlation(A_rand, N, max_shift=150)
    dens_r = len(A_rand) / N
    assert abs(avg_corr - dens_r * dens_r) < 0.02, f"Unexpected correlation {avg_corr} vs {dens_r**2}"
    print(
        f"[PASS] Pseudorandom set (p=0.35): density={dens_r:.4f}, |B|={len(B_r)}, |C|={len(C_r)}, "
        f"avg_shift_corr={avg_corr:.4f} ~ d^2={dens_r**2:.4f}"
    )

    # 5. Parity obstruction: B + B subset A fails for odd integers (density 1/2),
    #    whereas B + C subset A and shifted B + B + 1 subset A succeed.
    A_odd = {n for n in range(1, N + 1) if n % 2 == 1}
    # Exhaustive check that NO b in [1, N] satisfies b + b in A_odd
    assert all((2 * b) not in A_odd for b in range(1, N + 1)), "2b cannot be odd"
    # Yet B + C subset A_odd and B + B + 1 subset A_odd hold for arbitrarily large finite sets
    B_even = [2 * k for k in range(1, 51)]
    C_odd = [2 * k + 1 for k in range(1, 51)]
    verify_sumset(A_odd, B_even, C_odd)
    for b1 in B_even:
        for b2 in B_even:
            assert (b1 + b2 + 1) in A_odd
    print(
        f"[PASS] Parity obstruction on odd integers (density={len(A_odd)/N:.4f}): "
        f"0 solutions to b+b in A_odd, while |B|=|C|=50 witnesses B+C subset A_odd and B+B+1 subset A_odd."
    )

    print("ALL CHECKS PASSED.")


if __name__ == "__main__":
    main()
