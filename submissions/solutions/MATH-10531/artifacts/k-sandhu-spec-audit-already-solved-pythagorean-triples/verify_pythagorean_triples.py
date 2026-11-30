#!/usr/bin/env python3
"""Independent verification script for MATH-10531 spec_audit.

Verifies exact combinatorial quantities from Heule, Kullmann, and Marek (2016),
"Solving and Verifying the boolean Pythagorean Triples problem via Cube-and-Conquer"
(SAT 2016, LNCS 9710, arXiv:1605.00723):
1. Enumerates all Pythagorean triples (a, b, c) with 1 <= a < b < c <= N for N = 7824 and N = 7825.
2. Independently confirms the exact SAT formula counts reported in Section 3 (Pythagorean.tex):
   - F_7824: 6,492 occurring variables and 18,930 clauses (9,465 triples).
   - F_7825: 6,494 occurring variables and 18,944 clauses (9,472 triples).
3. Verifies the 7 new triples at c = 7825, including the two backbone-forcing triples
   5180^2 + 5865^2 = 7825^2 and 625^2 + 7800^2 = 7825^2 cited in Section 5.
4. Constructs and verifies a valid 2-coloring of {1, ..., 2000} with zero monochromatic
   Pythagorean triples.
"""

from __future__ import annotations

import math
import random
from typing import Dict, List, Set, Tuple


def enumerate_pythagorean_triples(N: int) -> List[Tuple[int, int, int]]:
    """Enumerate all integer triples (a, b, c) with 1 <= a < b < c <= N and a^2 + b^2 = c^2."""
    triples: Set[Tuple[int, int, int]] = set()
    m_limit = int(math.isqrt(N)) + 1
    for m in range(2, m_limit + 1):
        for n in range(1, m):
            if (m - n) % 2 == 1 and math.gcd(m, n) == 1:
                a0 = m * m - n * n
                b0 = 2 * m * n
                c0 = m * m + n * n
                if c0 > N:
                    break
                if a0 > b0:
                    a0, b0 = b0, a0
                k = 1
                while k * c0 <= N:
                    triples.add((k * a0, k * b0, k * c0))
                    k += 1
    return sorted(triples, key=lambda t: (t[2], t[0], t[1]))


def find_valid_2coloring(N: int, triples: List[Tuple[int, int, int]], seed: int = 160500723) -> Dict[int, int]:
    """Find a 2-coloring of {1..N} avoiding all monochromatic triples using WalkSAT-style local search."""
    rng = random.Random(seed)
    color = {x: rng.randint(0, 1) for x in range(1, N + 1)}
    occ: Dict[int, List[int]] = {x: [] for x in range(1, N + 1)}
    for idx, (a, b, c) in enumerate(triples):
        occ[a].append(idx)
        occ[b].append(idx)
        occ[c].append(idx)

    bad: Set[int] = set()
    for idx, (a, b, c) in enumerate(triples):
        if color[a] == color[b] == color[c]:
            bad.add(idx)

    steps = 0
    max_steps = 200_000
    while bad and steps < max_steps:
        steps += 1
        # Pick a random violated triple
        t_idx = rng.choice(tuple(bad))
        a, b, c = triples[t_idx]
        # Choose which variable to flip to minimize newly created violations (with small noise)
        if rng.random() < 0.25:
            flip_v = rng.choice((a, b, c))
        else:
            best_v = a
            best_delta = 10**9
            for v in (a, b, c):
                delta = 0
                for j in occ[v]:
                    x, y, z = triples[j]
                    was_bad = (color[x] == color[y] == color[z])
                    # After flipping v
                    cx = 1 - color[x] if x == v else color[x]
                    cy = 1 - color[y] if y == v else color[y]
                    cz = 1 - color[z] if z == v else color[z]
                    now_bad = (cx == cy == cz)
                    if now_bad and not was_bad:
                        delta += 1
                    elif was_bad and not now_bad:
                        delta -= 1
                if delta < best_delta:
                    best_delta = delta
                    best_v = v
            flip_v = best_v

        color[flip_v] = 1 - color[flip_v]
        for j in occ[flip_v]:
            x, y, z = triples[j]
            if color[x] == color[y] == color[z]:
                bad.add(j)
            else:
                bad.discard(j)

    assert not bad, f"Failed to find valid 2-coloring for N={N} within {max_steps} steps"
    return color


def main() -> None:
    print("=== MATH-10531 Verification: Boolean Pythagorean Triples (Heule-Kullmann-Marek 2016) ===")

    # 1. Enumerate all triples up to 7824 and 7825
    triples_7824 = enumerate_pythagorean_triples(7824)
    triples_7825 = enumerate_pythagorean_triples(7825)

    vars_7824 = {x for t in triples_7824 for x in t}
    vars_7825 = {x for t in triples_7825 for x in t}

    # Verify every triple satisfies a^2 + b^2 = c^2
    for a, b, c in triples_7825:
        assert 1 <= a < b < c <= 7825 and a * a + b * b == c * c

    # Exact match with Heule-Kullmann-Marek (arXiv:1605.00723, Pythagorean.tex line 678):
    # F_7824: 6492 occurring variables, 18930 clauses (2 clauses per triple)
    # F_7825: 6494 occurring variables, 18944 clauses (2 clauses per triple)
    assert len(triples_7824) == 9465, f"Expected 9465 triples for 7824, got {len(triples_7824)}"
    assert len(vars_7824) == 6492, f"Expected 6492 vars for 7824, got {len(vars_7824)}"
    assert 2 * len(triples_7824) == 18930

    assert len(triples_7825) == 9472, f"Expected 9472 triples for 7825, got {len(triples_7825)}"
    assert len(vars_7825) == 6494, f"Expected 6494 vars for 7825, got {len(vars_7825)}"
    assert 2 * len(triples_7825) == 18944

    print(
        f"[PASS] F_7824 exact match: {len(vars_7824)} occurring vars, "
        f"{len(triples_7824)} triples ({2 * len(triples_7824)} SAT clauses)."
    )
    print(
        f"[PASS] F_7825 exact match: {len(vars_7825)} occurring vars, "
        f"{len(triples_7825)} triples ({2 * len(triples_7825)} SAT clauses)."
    )

    # 2. Verify the 7 new triples at c = 7825 and the 2 backbone-forcing triples from Section 5
    new_at_7825 = [t for t in triples_7825 if t[2] == 7825]
    assert len(new_at_7825) == 7
    assert (5180, 5865, 7825) in new_at_7825
    assert (625, 7800, 7825) in new_at_7825
    print(f"[PASS] Verified all {len(new_at_7825)} triples with c=7825, including (5180,5865,7825) and (625,7800,7825).")

    # 3. Verify explicit valid 2-coloring of {1..2000} avoiding all monochromatic Pythagorean triples
    N_sub = 2000
    triples_2000 = [t for t in triples_7824 if t[2] <= N_sub]
    coloring = find_valid_2coloring(N_sub, triples_2000)
    for a, b, c in triples_2000:
        assert not (coloring[a] == coloring[b] == coloring[c]), f"Monochromatic triple {(a, b, c)}"
    print(
        f"[PASS] Constructed and verified explicit valid 2-coloring of {{1..{N_sub}}} "
        f"avoiding all {len(triples_2000)} Pythagorean triples."
    )

    print("ALL CHECKS PASSED.")


if __name__ == "__main__":
    main()
